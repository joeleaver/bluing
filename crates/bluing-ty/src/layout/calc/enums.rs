//! The layouts of enums with several variants, as rustc computes them:
//! tagged, or with the other variants in a niche of the largest one.

use std::cmp;
use std::collections::BTreeSet;

use bluing_hir::hir::Repr;

use super::{CalcError, StructKind, absent, scalar_pair, univariant};
use crate::layout::abi::{
    BackendRepr, FieldsShape, Integer, Layout, Niche, OBJ_SIZE_BOUND, Primitive, Scalar,
    TagEncoding, VariantLayout, Variants, WrappingRange, align_to, sign_extend, unsigned_int_max,
};

/// An enum with several variants: tagged, or using a niche of its largest
/// variant, whichever is smaller (or else has the larger niche, or else
/// tagged).
pub(super) fn enum_(
    repr: Repr,
    variants: &[Vec<&Layout>],
    discriminants: &[i128],
) -> Result<Layout, CalcError> {
    let niche_filling = if repr.c || variants.len() < 2 {
        None
    } else {
        niche_filling_layout(repr, variants)
    };
    let tagged = tagged_layout(repr, variants, discriminants)?;
    Ok(match niche_filling {
        Some(niche) => {
            let niche_size = |layout: &Layout| layout.largest_niche.map_or(0, Niche::available);
            match (
                tagged.size.cmp(&niche.size),
                niche_size(&tagged).cmp(&niche_size(&niche)),
            ) {
                (cmp::Ordering::Greater, _) | (cmp::Ordering::Equal, cmp::Ordering::Less) => niche,
                _ => tagged,
            }
        }
        None => tagged,
    })
}

/// The variants other than the largest stored in the invalid values of a
/// niche of the largest, if they fit around it.
fn niche_filling_layout(repr: Repr, variants: &[Vec<&Layout>]) -> Option<Layout> {
    let mut align = 1;
    let mut unadjusted_abi_align = align;
    let mut variant_aligns = Vec::with_capacity(variants.len());
    let mut variant_layouts = variants
        .iter()
        .map(|fields| {
            let layout = univariant(fields, repr, StructKind::AlwaysSized).ok()?;
            variant_aligns.push(layout.align);
            align = align.max(layout.align);
            unadjusted_abi_align = unadjusted_abi_align.max(layout.unadjusted_abi_align);
            Some(VariantLayout::from_layout(layout))
        })
        .collect::<Option<Vec<_>>>()?;
    // The last largest, as `max_by_key` picks it.
    let largest = variant_layouts
        .iter()
        .enumerate()
        .max_by_key(|(_, layout)| layout.size)
        .map(|(index, _)| index)?;
    let needs_tag = |index: usize| index != largest && !absent(&variants[index]);
    let first = (0..variants.len()).find(|&index| needs_tag(index))?;
    let last = (0..variants.len()).rev().find(|&index| needs_tag(index))?;
    let count = (last - first) as u128 + 1;
    let niche = variant_layouts[largest].largest_niche?;
    let (niche_start, niche_scalar) = niche.reserve(count)?;
    let niche_offset = niche.offset;
    let niche_size = niche.value.size();
    let size = align_to(variant_layouts[largest].size, align);
    for (index, layout) in variant_layouts.iter_mut().enumerate() {
        if index == largest {
            continue;
        }
        layout.largest_niche = None;
        if layout.size <= niche_offset {
            // It fits before the niche.
            continue;
        }
        // Or after it.
        let this_offset = align_to(niche_offset + niche_size, variant_aligns[index]);
        if this_offset + layout.size > size {
            return None;
        }
        for offset in &mut layout.field_offsets {
            *offset += this_offset;
        }
        if !layout.uninhabited {
            layout.backend_repr = BackendRepr::Memory { sized: true };
        }
        layout.size += this_offset;
    }
    let largest_niche = Niche::from_scalar(niche_offset, niche_scalar);
    let others_zst = variant_layouts
        .iter()
        .enumerate()
        .all(|(index, layout)| index == largest || layout.size == 0);
    let same_size = size == variant_layouts[largest].size;
    let same_align = align == variant_aligns[largest];
    let uninhabited = variant_layouts.iter().all(|layout| layout.uninhabited);
    let backend_repr = if same_size && same_align && others_zst {
        match variant_layouts[largest].backend_repr {
            BackendRepr::Scalar(_) => BackendRepr::Scalar(niche_scalar),
            BackendRepr::ScalarPair(first, second) => {
                // Only the niche is sure to be initialized.
                if niche_offset == 0 {
                    BackendRepr::ScalarPair(niche_scalar, second.to_union())
                } else {
                    BackendRepr::ScalarPair(first.to_union(), niche_scalar)
                }
            }
            BackendRepr::Memory { .. } => BackendRepr::Memory { sized: true },
        }
    } else {
        BackendRepr::Memory { sized: true }
    };
    Some(Layout {
        size,
        align,
        backend_repr,
        fields: FieldsShape::Arbitrary {
            offsets: vec![niche_offset],
            in_memory_order: vec![0],
        },
        largest_niche,
        uninhabited,
        variants: Variants::Multiple {
            tag: niche_scalar,
            tag_encoding: TagEncoding::Niche {
                untagged_variant: largest as u32,
                niche_variants: (first as u32, last as u32),
                niche_start,
            },
            tag_field: 0,
            variants: variant_layouts,
        },
        unadjusted_abi_align,
    })
}

/// The tag type for discriminants from `min` to `max`, and whether it is
/// signed: the smallest that fits (unsigned if it can be), at least `i32`
/// for `repr(C)`.
fn discr_range_of_repr(repr: Repr, min: i128, max: i128) -> (Integer, bool) {
    let unsigned_fit = Integer::fit_unsigned(cmp::max(min as u128, max as u128));
    let signed_fit = cmp::max(Integer::fit_signed(min), Integer::fit_signed(max));
    let at_least = if repr.c {
        crate::layout::abi::C_ENUM_MIN_SIZE
    } else {
        Integer::I8
    };
    if unsigned_fit <= signed_fit {
        (cmp::max(unsigned_fit, at_least), false)
    } else {
        (cmp::max(signed_fit, at_least), true)
    }
}

/// An enum with its discriminant in a tag before the fields of every
/// variant. The discriminants are `isize`s (no `repr(int)`).
fn tagged_layout(
    repr: Repr,
    variants: &[Vec<&Layout>],
    discriminants: &[i128],
) -> Result<Layout, CalcError> {
    // The valid discriminants, those of inhabited variants (all of them
    // with `repr(C)`), sign-extended from `isize`.
    let discr_size = Integer::ptr_sized().size();
    let valid: BTreeSet<i128> = discriminants
        .iter()
        .enumerate()
        .filter(|&(index, _)| repr.c || variants[index].iter().all(|field| !field.uninhabited))
        .map(|(_, &value)| sign_extend(value as u128, discr_size))
        .collect();
    // The largest gap between consecutive valid discriminants (wrapping
    // around) is left invalid: `max` is before it, `min` after it.
    let next = valid.iter().copied().chain(valid.first().copied()).skip(1);
    let largest_gap = valid.iter().copied().zip(next).max_by_key(|&(start, end)| {
        if start > end {
            let distance = start.wrapping_sub(end);
            Integer::ptr_sized().signed_max().wrapping_sub(distance) as u128
        } else {
            end.wrapping_sub(start) as u128
        }
    });
    let (max, min) = largest_gap.unwrap_or((0, 0));
    let (min_ity, signed) = discr_range_of_repr(repr, min, max);
    let mut align = 1;
    let mut unadjusted_abi_align = align;
    let mut size = 0;
    // The smallest alignment of a first field, to widen the tag to.
    let mut start_align = 256;
    // `repr(C)` is a tag and a union of the variants, aligned for both.
    let mut prefix_align = min_ity.align();
    if repr.c {
        for fields in variants {
            for field in fields {
                prefix_align = prefix_align.max(field.align);
            }
        }
    }
    let mut layout_variants = Vec::with_capacity(variants.len());
    for fields in variants {
        let layout = univariant(
            fields,
            repr,
            StructKind::Prefixed(min_ity.size(), prefix_align),
        )?;
        for index in layout.fields.by_increasing_offset() {
            let field = fields[index];
            if !field.is_1zst() {
                start_align = start_align.min(field.align);
                break;
            }
        }
        size = size.max(layout.size);
        align = align.max(layout.align);
        unadjusted_abi_align = unadjusted_abi_align.max(layout.unadjusted_abi_align);
        layout_variants.push(VariantLayout::from_layout(layout));
    }
    size = align_to(size, align);
    if size >= OBJ_SIZE_BOUND {
        return Err(CalcError::SizeOverflow);
    }
    // A tag as wide as the first fields' alignment (padding otherwise).
    let mut ity = if repr.c {
        min_ity
    } else {
        Integer::for_align(start_align).unwrap_or(min_ity)
    };
    if ity <= min_ity {
        ity = min_ity;
    } else {
        let old_size = min_ity.size();
        let new_size = ity.size();
        for variant in &mut layout_variants {
            for offset in &mut variant.field_offsets {
                if *offset <= old_size {
                    assert_eq!(*offset, old_size);
                    *offset = new_size;
                }
            }
            if variant.size <= old_size {
                variant.size = new_size;
            }
        }
    }
    let tag_mask = unsigned_int_max(ity.size());
    let tag = Scalar::Initialized {
        value: Primitive::Int(ity, signed),
        valid_range: WrappingRange {
            start: min as u128 & tag_mask,
            end: max as u128 & tag_mask,
        },
    };
    let uninhabited = layout_variants.iter().all(|variant| variant.uninhabited);
    let mut backend_repr = BackendRepr::Memory { sized: true };
    if tag.size() == size {
        backend_repr = BackendRepr::Scalar(tag);
    } else if let Some(pair) = common_scalar_pair(variants, &layout_variants, tag, align, size) {
        backend_repr = pair;
    }
    // A downcast changes nothing, so variants with fields are passed as
    // the whole enum.
    if matches!(
        backend_repr,
        BackendRepr::Scalar(_) | BackendRepr::ScalarPair(..)
    ) {
        for variant in &mut layout_variants {
            if matches!(variant.backend_repr, BackendRepr::Memory { .. }) && variant.has_fields() {
                variant.backend_repr = backend_repr;
                variant.size = variant.size.max(size);
            }
        }
    }
    Ok(Layout {
        size,
        align,
        backend_repr,
        fields: FieldsShape::Arbitrary {
            offsets: vec![0],
            in_memory_order: vec![0],
        },
        largest_niche: Niche::from_scalar(0, tag),
        uninhabited,
        variants: Variants::Multiple {
            tag,
            tag_encoding: TagEncoding::Direct,
            tag_field: 0,
            variants: layout_variants,
        },
        unadjusted_abi_align,
    })
}

/// A tagged enum is a scalar pair of the tag and one primitive if every
/// variant has at most one field that is not zero-sized, a scalar of the
/// same primitive at the same offset, which matches the pair's layout.
fn common_scalar_pair(
    variants: &[Vec<&Layout>],
    layout_variants: &[VariantLayout],
    tag: Scalar,
    align: u64,
    size: u64,
) -> Option<BackendRepr> {
    let mut common: Option<(Primitive, u64)> = None;
    let mut initialized_in_all = true;
    for (fields, layout) in variants.iter().zip(layout_variants) {
        let mut non_zst = fields
            .iter()
            .zip(&layout.field_offsets)
            .filter(|(field, _)| !field.is_zst());
        let (field, &offset) = match (non_zst.next(), non_zst.next()) {
            (None, None) => {
                initialized_in_all = false;
                continue;
            }
            (Some(pair), None) => pair,
            _ => return None,
        };
        let BackendRepr::Scalar(scalar) = field.backend_repr else {
            return None;
        };
        initialized_in_all &= matches!(scalar, Scalar::Initialized { .. });
        let primitive = scalar.primitive();
        common = Some(match common {
            None => (primitive, offset),
            Some((old, common_offset)) => {
                if offset != common_offset {
                    return None;
                }
                let new = match (old, primitive) {
                    (x, y) if x == y => x,
                    // Integers of one size, the first's signedness.
                    (p @ Primitive::Int(x, _), Primitive::Int(y, _)) if x == y => p,
                    // Integers mixed with pointers are pointers.
                    (p @ Primitive::Pointer, i @ Primitive::Int(..))
                    | (i @ Primitive::Int(..), p @ Primitive::Pointer)
                        if p.size() == i.size() && p.align() == i.align() =>
                    {
                        p
                    }
                    _ => return None,
                };
                (new, common_offset)
            }
        });
    }
    let (primitive, offset) = common?;
    let scalar = if initialized_in_all {
        Scalar::full(primitive)
    } else {
        Scalar::Union { value: primitive }
    };
    let pair = scalar_pair(tag, scalar);
    let FieldsShape::Arbitrary {
        offsets: pair_offsets,
        ..
    } = &pair.fields
    else {
        unreachable!("a pair's fields are arbitrary")
    };
    (pair_offsets[0] == 0 && pair_offsets[1] == offset && align == pair.align && size == pair.size)
        .then_some(pair.backend_repr)
}
