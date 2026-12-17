//! Computing layouts from the layouts of fields, as rustc's
//! `rustc_abi::LayoutCalculator` does: structs (fields reordered to
//! minimize padding and place niches at an end, unless `repr(C)`), enums
//! (a tag, or the niche of one variant's fields), arrays and the scalar
//! layouts.

mod enums;

use std::cmp;

use bluing_hir::hir::Repr;

use super::abi::{
    BackendRepr, FieldsShape, Layout, Niche, OBJ_SIZE_BOUND, Scalar, Variants, align_to,
};

/// Why a layout cannot be computed from its fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalcError {
    /// An unsized field where a sized one is needed.
    UnexpectedUnsized,
    /// Too large for wasm32.
    SizeOverflow,
}

/// How a struct-like layout may be laid out.
#[derive(Clone, Copy, Debug)]
pub enum StructKind {
    /// A tuple, or a struct whose last field cannot be unsized.
    AlwaysSized,
    /// A struct whose last field may be unsized (it is never reordered).
    MaybeUnsized,
    /// A variant after a tag of the given size and alignment.
    Prefixed(u64, u64),
}

/// Towards which end of a struct the largest niche is placed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NicheBias {
    Start,
    End,
}

pub fn scalar(scalar: Scalar) -> Layout {
    Layout {
        size: scalar.size(),
        align: scalar.align(),
        backend_repr: BackendRepr::Scalar(scalar),
        fields: FieldsShape::Primitive,
        largest_niche: Niche::from_scalar(0, scalar),
        uninhabited: false,
        variants: Variants::Single { index: 0 },
        unadjusted_abi_align: scalar.align(),
    }
}

pub fn scalar_pair(a: Scalar, b: Scalar) -> Layout {
    let b_align = b.align();
    let align = a.align().max(b_align);
    let b_offset = align_to(a.size(), b_align);
    let size = align_to(b_offset + b.size(), align);
    // The last largest niche, `b`'s if they are equal.
    let largest_niche = Niche::from_scalar(b_offset, b)
        .into_iter()
        .chain(Niche::from_scalar(0, a))
        .max_by_key(|niche| niche.available());
    Layout {
        size,
        align,
        backend_repr: BackendRepr::ScalarPair(a, b),
        fields: FieldsShape::Arbitrary {
            offsets: vec![0, b_offset],
            in_memory_order: vec![0, 1],
        },
        largest_niche,
        uninhabited: false,
        variants: Variants::Single { index: 0 },
        unadjusted_abi_align: align,
    }
}

/// A layout without fields or size: a function item, or (unsized)
/// `dyn Trait`.
pub fn unit(sized: bool) -> Layout {
    Layout {
        size: 0,
        align: 1,
        backend_repr: BackendRepr::Memory { sized },
        fields: FieldsShape::Arbitrary {
            offsets: Vec::new(),
            in_memory_order: Vec::new(),
        },
        largest_niche: None,
        uninhabited: false,
        variants: Variants::Single { index: 0 },
        unadjusted_abi_align: 1,
    }
}

/// `!`, and enums without values.
pub fn never_type() -> Layout {
    Layout {
        size: 0,
        align: 1,
        backend_repr: BackendRepr::Memory { sized: true },
        fields: FieldsShape::Primitive,
        largest_niche: None,
        uninhabited: true,
        variants: Variants::Empty,
        unadjusted_abi_align: 1,
    }
}

/// An array of `count` elements, or a slice (`None`).
pub fn array_like(element: &Layout, count: Option<u64>) -> Result<Layout, CalcError> {
    let length = count.unwrap_or(0);
    let size = element
        .size
        .checked_mul(length)
        .filter(|&size| size < OBJ_SIZE_BOUND)
        .ok_or(CalcError::SizeOverflow)?;
    Ok(Layout {
        size,
        align: element.align,
        backend_repr: BackendRepr::Memory {
            sized: count.is_some(),
        },
        fields: FieldsShape::Array {
            stride: element.size,
            count: length,
        },
        largest_niche: element.largest_niche.filter(|_| length != 0),
        uninhabited: element.uninhabited && length != 0,
        variants: Variants::Single { index: 0 },
        unadjusted_abi_align: element.align,
    })
}

/// A variant is absent if it has no values and only zero-sized fields of
/// alignment 1: it needs no tag value.
fn absent(fields: &[&Layout]) -> bool {
    fields.iter().any(|field| field.uninhabited) && fields.iter().all(|field| field.is_1zst())
}

/// A struct (or tuple) of `fields`, with the largest niche towards the
/// start, or towards the end when that is closer to an edge.
pub fn univariant(fields: &[&Layout], repr: Repr, kind: StructKind) -> Result<Layout, CalcError> {
    let layout = univariant_biased(fields, repr, kind, NicheBias::Start)?;
    // Enums prefer niches near either end of a variant, so that smaller
    // variants fit beside them.
    if !matches!(kind, StructKind::MaybeUnsized)
        && let Some(niche) = layout.largest_niche
    {
        let head_space = niche.offset;
        let niche_len = niche.value.size();
        let tail_space = layout.size - head_space - niche_len;
        if fields.len() > 1 && head_space != 0 && tail_space > 0 {
            let alt_layout = univariant_biased(fields, repr, kind, NicheBias::End)
                .expect("the alternative layout is computed like the first");
            let alt_niche = alt_layout
                .largest_niche
                .expect("the alternative layout has the same niche");
            let alt_head_space = alt_niche.offset;
            if alt_head_space > head_space && alt_head_space > tail_space {
                return Ok(alt_layout);
            }
        }
    }
    Ok(layout)
}

fn univariant_biased(
    fields: &[&Layout],
    repr: Repr,
    kind: StructKind,
    niche_bias: NicheBias,
) -> Result<Layout, CalcError> {
    let mut align = 1;
    let mut in_memory_order: Vec<u32> = (0..fields.len() as u32).collect();
    let optimize_field_order = !repr.c;
    let end = if let StructKind::MaybeUnsized = kind {
        fields.len() - 1
    } else {
        fields.len()
    };
    let fields_excluding_tail = &fields[..end];
    if optimize_field_order && fields.len() > 1 {
        // The layout may not depend on an unsizable tail.
        let max_field_align = fields_excluding_tail
            .iter()
            .map(|field| field.align)
            .max()
            .unwrap_or(1);
        let largest_niche_size = fields_excluding_tail
            .iter()
            .filter_map(|field| field.largest_niche)
            .map(Niche::available)
            .max()
            .unwrap_or(0);
        // `log2` of a field's effective alignment, grouping `[u8; 4]` with
        // fields aligned to 4.
        let alignment_group_key = |layout: &Layout| -> u64 {
            let niche_size = layout.largest_niche.map_or(0, Niche::available);
            let size_as_align = layout.align.max(layout.size).trailing_zeros();
            let key = if largest_niche_size > 0 {
                match niche_bias {
                    NicheBias::Start => max_field_align.trailing_zeros().min(size_as_align),
                    NicheBias::End if niche_size == largest_niche_size => {
                        layout.align.trailing_zeros()
                    }
                    NicheBias::End => size_as_align,
                }
            } else {
                size_as_align
            };
            u64::from(key)
        };
        let optimizing = &mut in_memory_order[..end];
        match kind {
            StructKind::AlwaysSized | StructKind::MaybeUnsized => {
                optimizing.sort_by_key(|&index| {
                    let field = fields[index as usize];
                    let niche_size = field.largest_niche.map_or(0, Niche::available);
                    let niche_size_key = match niche_bias {
                        NicheBias::Start => !niche_size,
                        NicheBias::End => niche_size,
                    };
                    let inner_niche_offset_key = match niche_bias {
                        NicheBias::Start => field.largest_niche.map_or(0, |niche| niche.offset),
                        NicheBias::End => field
                            .largest_niche
                            .map_or(0, |niche| !(field.size - niche.value.size() - niche.offset)),
                    };
                    (
                        cmp::Reverse(alignment_group_key(field)),
                        niche_size_key,
                        inner_niche_offset_key,
                    )
                });
            }
            StructKind::Prefixed(..) => {
                // Increasing alignment, the largest niche of each group
                // last, where a jagged enum can use it.
                optimizing.sort_by_key(|&index| {
                    let field = fields[index as usize];
                    let niche_size = field.largest_niche.map_or(0, Niche::available);
                    (alignment_group_key(field), niche_size)
                });
            }
        }
    }
    let mut unsized_field = false;
    let mut offsets = vec![0; fields.len()];
    let mut offset = 0;
    let mut largest_niche: Option<Niche> = None;
    let mut largest_niche_available = 0;
    if let StructKind::Prefixed(prefix_size, prefix_align) = kind {
        align = align.max(prefix_align);
        offset = align_to(prefix_size, prefix_align);
    }
    for &index in &in_memory_order {
        let field = fields[index as usize];
        if unsized_field {
            return Err(CalcError::UnexpectedUnsized);
        }
        if field.is_unsized() {
            if let StructKind::MaybeUnsized = kind {
                unsized_field = true;
            } else {
                return Err(CalcError::UnexpectedUnsized);
            }
        }
        offset = align_to(offset, field.align);
        align = align.max(field.align);
        offsets[index as usize] = offset;
        if let Some(mut niche) = field.largest_niche {
            let available = niche.available();
            let prefer_new_niche = match niche_bias {
                NicheBias::Start => available > largest_niche_available,
                // Of equal niches, the last.
                NicheBias::End => available >= largest_niche_available,
            };
            if prefer_new_niche {
                largest_niche_available = available;
                niche.offset += offset;
                largest_niche = Some(niche);
            }
        }
        offset = offset
            .checked_add(field.size)
            .ok_or(CalcError::SizeOverflow)?;
    }
    let unadjusted_abi_align = align;
    let size = align_to(offset, align);
    if size >= OBJ_SIZE_BOUND {
        return Err(CalcError::SizeOverflow);
    }
    let mut layout_of_single_non_zst_field = None;
    let sized = !unsized_field;
    let mut backend_repr = BackendRepr::Memory { sized };
    let optimize_abi = !repr.c;
    // A struct of one scalar or pair, or of two scalars, is passed as such.
    if sized && size > 0 {
        let mut non_zst_fields = fields
            .iter()
            .enumerate()
            .filter(|(_, field)| !field.is_zst());
        match (
            non_zst_fields.next(),
            non_zst_fields.next(),
            non_zst_fields.next(),
        ) {
            (Some((i, field)), None, None) => {
                layout_of_single_non_zst_field = Some(*field);
                if offsets[i] == 0 && align == field.align && size == field.size {
                    match field.backend_repr {
                        BackendRepr::Scalar(_) if optimize_abi => {
                            backend_repr = field.backend_repr;
                        }
                        BackendRepr::ScalarPair(..) => backend_repr = field.backend_repr,
                        _ => {}
                    }
                }
            }
            (Some((i, a)), Some((j, b)), None) => {
                if let (BackendRepr::Scalar(a), BackendRepr::Scalar(b)) =
                    (a.backend_repr, b.backend_repr)
                {
                    // By offset, not by field order.
                    let ((i, a), (j, b)) = if offsets[i] < offsets[j] {
                        ((i, a), (j, b))
                    } else {
                        ((j, b), (i, a))
                    };
                    let pair = scalar_pair(a, b);
                    let FieldsShape::Arbitrary {
                        offsets: pair_offsets,
                        ..
                    } = &pair.fields
                    else {
                        unreachable!("a pair's fields are arbitrary")
                    };
                    if offsets[i] == pair_offsets[0]
                        && offsets[j] == pair_offsets[1]
                        && align == pair.align
                        && size == pair.size
                    {
                        backend_repr = pair.backend_repr;
                    }
                }
            }
            _ => {}
        }
    }
    let uninhabited = fields.iter().any(|field| field.uninhabited);
    let unadjusted_abi_align = if repr.transparent {
        layout_of_single_non_zst_field.map_or(align, |field| field.unadjusted_abi_align)
    } else {
        unadjusted_abi_align
    };
    Ok(Layout {
        size,
        align,
        backend_repr,
        fields: FieldsShape::Arbitrary {
            offsets,
            in_memory_order,
        },
        largest_niche,
        uninhabited,
        variants: Variants::Single { index: 0 },
        unadjusted_abi_align,
    })
}

/// The layout of a struct or enum whose variants have the given fields
/// (an enum's variants with what gives their discriminants, in order,
/// which only an enum with several variants asks, as rustc's lazy
/// iterator). A struct whose last field may be unsized is not
/// `always_sized`.
pub fn struct_or_enum(
    repr: Repr,
    variants: &[Vec<&Layout>],
    discriminants: Option<&mut dyn FnMut() -> Vec<i128>>,
    always_sized: bool,
) -> Result<Layout, CalcError> {
    let is_enum = discriminants.is_some();
    let inhibit_enum_layout_opt = repr.c;
    let mut present =
        (0..variants.len()).filter(|&index| inhibit_enum_layout_opt || !absent(&variants[index]));
    let (present_first, present_second) = (present.next(), present.next());
    let present_first = match present_first {
        Some(first) => first,
        // No variant, or only absent ones: no values.
        None if is_enum => return Ok(never_type()),
        None => 0,
    };
    match discriminants {
        Some(discriminants) if present_second.is_some() || inhibit_enum_layout_opt => {
            enums::enum_(repr, variants, &discriminants())
        }
        _ => {
            let kind = if is_enum || variants[present_first].is_empty() || always_sized {
                StructKind::AlwaysSized
            } else {
                StructKind::MaybeUnsized
            };
            let mut layout = univariant(&variants[present_first], repr, kind)?;
            layout.variants = Variants::Single {
                index: present_first as u32,
            };
            Ok(layout)
        }
    }
}
