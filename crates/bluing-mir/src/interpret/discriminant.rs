//! Reading and writing which variant an enum is, as rustc's
//! `interpret/discriminant.rs`: the variant's index among its enum's
//! variants, its discriminant (the value an `as` cast and a `match` see,
//! always an `isize` in MIR), and its tag (how the layout stores it: the
//! discriminant itself, or a value in a niche of another variant).

use bluing_hir::VariantId;
use bluing_ty::layout::{Layout, Primitive, Scalar as ScalarLayout, TagEncoding, Variants};
use bluing_ty::ty::{AdtId, TyKind};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::place::Place;
use super::util::{mask, sign_extend};
use super::value::Scalar;

impl Interp<'_, '_, '_> {
    /// The index of `variant` among its enum's variants.
    pub fn variant_index(&self, variant: VariantId) -> u32 {
        let hir = self.ev.cx.hir;
        let parent = hir.variants[variant].parent;
        let index = hir.enums[parent]
            .variants
            .iter()
            .position(|&other| other == variant)
            .expect("a variant is one of its enum's");
        index as u32
    }

    /// Variant `index` of the enum in `place`.
    fn variant_id(&self, place: &Place, index: u32) -> Option<VariantId> {
        match self.ev.cx.interner.kind(place.ty) {
            TyKind::Adt(AdtId::Enum(id), _) => {
                Some(self.ev.cx.hir.enums[*id].variants[index as usize])
            }
            _ => None,
        }
    }

    /// The discriminant of variant `index` of the value in `place` (0 for
    /// what is not an enum).
    pub fn discriminant_of(&mut self, place: &Place, index: u32) -> i128 {
        match self.variant_id(place, index) {
            Some(variant) => self.ev.cx.discriminant_for_variant(self.ev.q, variant),
            None => 0,
        }
    }

    /// The index of the variant the value in `place` is. Reading the tag
    /// of an uninhabited variant, or one no variant has, is an error.
    pub fn read_discriminant(&mut self, place: &Place) -> EvalResult<u32> {
        let (tag, encoding, tag_field) = match &place.layout.variants {
            Variants::Empty => return Err(EvalError::UninhabitedEnumVariantRead),
            &Variants::Single { index } => {
                if place.layout.uninhabited {
                    return Err(EvalError::UninhabitedEnumVariantRead);
                }
                return Ok(index);
            }
            &Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                ..
            } => (tag, tag_encoding, tag_field),
        };
        let size = tag.size();
        let tag_ptr = place
            .ptr
            .wrapping_offset(place.layout.fields.offset(tag_field as usize));
        let tag_value = self.read_scalar_at(tag_ptr, size, tag.align())?;
        let index = match encoding {
            TagEncoding::Direct => {
                let Scalar::Int { bits, .. } = tag_value else {
                    return Err(EvalError::InvalidTag(scalar_hex(tag_value)));
                };
                if !contains(tag, bits) {
                    return Err(EvalError::InvalidTag(scalar_hex(tag_value)));
                }
                // The tag, as the discriminant's `isize`.
                let signed = matches!(tag.primitive(), Primitive::Int(_, true));
                let value = if signed {
                    sign_extend(bits, size)
                } else {
                    bits as i128
                };
                let discr_size = super::memory::POINTER_SIZE;
                let discr = value as u128 & mask(discr_size);
                let variants = self.variant_count(place);
                (0..variants)
                    .find(|&index| {
                        self.discriminant_of(place, index) as u128 & mask(discr_size) == discr
                    })
                    .ok_or_else(|| EvalError::InvalidTag(scalar_hex(tag_value)))?
            }
            TagEncoding::Niche {
                untagged_variant,
                niche_variants: (start, end),
                niche_start,
            } => match tag_value {
                Scalar::Ptr(ptr) => {
                    // A pointer is not null, so it is the untagged variant
                    // when the niche is null alone.
                    let in_bounds = match ptr.provenance {
                        Some(provenance) => self
                            .alloc_info(provenance.alloc)?
                            .is_some_and(|(size, ..)| ptr.offset <= size),
                        None => false,
                    };
                    if !(niche_start == 0 && start == end && in_bounds) {
                        return Err(EvalError::InvalidTag(scalar_hex(tag_value)));
                    }
                    untagged_variant
                }
                Scalar::Int { bits, .. } => {
                    let relative = bits.wrapping_sub(niche_start) & mask(size);
                    if relative <= u128::from(end - start) {
                        let index = start + relative as u32;
                        if index == untagged_variant {
                            return Err(EvalError::InvalidTag(scalar_hex(tag_value)));
                        }
                        index
                    } else {
                        if !contains(tag, bits) {
                            return Err(EvalError::InvalidTag(scalar_hex(tag_value)));
                        }
                        untagged_variant
                    }
                }
            },
        };
        if variant_uninhabited(&place.layout, index) {
            return Err(EvalError::UninhabitedEnumVariantRead);
        }
        Ok(index)
    }

    /// Writes the tag of variant `index` to `dest` (its fields are written
    /// already: a variant encoded in a niche of another must be the one
    /// they say).
    pub fn write_discriminant(&mut self, index: u32, dest: &Place) -> EvalResult<()> {
        if variant_uninhabited(&dest.layout, index) {
            return Err(EvalError::UninhabitedEnumVariantWritten);
        }
        let tag = match dest.layout.variants {
            Variants::Empty => unreachable!("an empty layout's variants are uninhabited"),
            Variants::Single { .. } => None,
            Variants::Multiple {
                tag,
                tag_encoding: TagEncoding::Direct,
                tag_field,
                ..
            } => {
                let discr = self.discriminant_of(dest, index) as u128;
                Some((Scalar::from_uint(discr, tag.size()), tag, tag_field))
            }
            Variants::Multiple {
                tag_encoding:
                    TagEncoding::Niche {
                        untagged_variant, ..
                    },
                ..
            } if untagged_variant == index => None,
            Variants::Multiple {
                tag,
                tag_encoding:
                    TagEncoding::Niche {
                        niche_variants: (start, end),
                        niche_start,
                        ..
                    },
                tag_field,
                ..
            } => {
                assert!((start..=end).contains(&index), "a niche variant");
                let relative = u128::from(index - start);
                let value = relative.wrapping_add(niche_start);
                Some((Scalar::from_uint(value, tag.size()), tag, tag_field))
            }
        };
        match tag {
            Some((value, tag, tag_field)) => {
                let offset = dest.layout.fields.offset(tag_field as usize);
                self.write_scalar_at(dest.ptr.wrapping_offset(offset), value, tag.align())
            }
            None => {
                if self.read_discriminant(dest)? != index {
                    let ty = self.ev.cx.display(dest.ty, None);
                    return Err(EvalError::InvalidNichedEnumVariantWritten(ty));
                }
                Ok(())
            }
        }
    }

    fn variant_count(&self, place: &Place) -> u32 {
        match self.ev.cx.interner.kind(place.ty) {
            TyKind::Adt(AdtId::Enum(id), _) => self.ev.cx.hir.enums[*id].variants.len() as u32,
            _ => 1,
        }
    }
}

/// Whether variant `index` of `layout` has no values.
pub fn variant_uninhabited(layout: &Layout, index: u32) -> bool {
    match &layout.variants {
        Variants::Empty => true,
        &Variants::Single { index: only } => layout.uninhabited || only != index,
        Variants::Multiple { variants, .. } => variants[index as usize].uninhabited,
    }
}

/// Whether `bits` is a valid value of `scalar`.
pub fn contains(scalar: ScalarLayout, bits: u128) -> bool {
    let range = scalar.valid_range();
    if range.start <= range.end {
        range.start <= bits && bits <= range.end
    } else {
        range.start <= bits || bits <= range.end
    }
}

/// A scalar as rustc prints one in hexadecimal: as wide as its size
/// (`0x01`), or the pointer.
pub fn scalar_hex(scalar: Scalar) -> String {
    match scalar {
        Scalar::Int { bits, size } => format!("0x{bits:0width$x}", width = usize::from(size) * 2),
        Scalar::Ptr(ptr) => format!("pointer to {ptr}"),
    }
}
