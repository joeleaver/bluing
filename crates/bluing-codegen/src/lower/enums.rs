//! Which variant a value is: its tag written when a variant is built
//! (rustc's `codegen_tag_value` and `codegen_set_discr`, `place.rs` in
//! `rustc_codegen_ssa/src/mir`) and read back as the discriminant
//! (`codegen_get_discr`, `operand.rs`): the discriminant itself in a tag
//! field, or a value in a niche of another variant's field, decoded as
//! rustc does, at the tag's width (up to 128 bits, a pointer's as an
//! unsigned integer).

use bluing_hir::resolve::FieldOwner;
use bluing_mir::interpret::Scalar as Value;
use bluing_mir::mir::{BinOp, Place};
use bluing_ty::layout::abi::{sign_extend, unsigned_int_max};
use bluing_ty::layout::{Layout, Primitive, Scalar, TagEncoding, Variants, calc};
use bluing_ty::ty::{AdtId, IntTy, Ty, TyKind};

use super::Unsupported;
use super::analyze::layout_of;
use super::function::FunctionCx;
use super::place::PlaceRef;
use super::rvalue::Int;
use super::wide::Halves;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// A tag to write: its field, its scalar and its bits.
pub(super) struct Tag {
    pub field: usize,
    pub scalar: Scalar,
    pub bits: u128,
}

/// A variant without values (rustc's `UninhabitedVariantError`).
pub(super) struct Uninhabited;

/// A niche-encoded tag read, and its encoding.
struct NicheTag {
    value: TagValue,
    tag: Scalar,
    int: Int,
    untagged_variant: u32,
    start: u32,
    end: u32,
    niche_start: u128,
}

/// A tag's value in wasm locals: one, or a 128-bit one's halves.
#[derive(Clone, Copy)]
enum TagValue {
    One(u32),
    Wide(Halves),
}

impl FunctionCx<'_, '_, '_> {
    /// The discriminant of variant `index` of `ty` (0 for what is not an
    /// enum).
    fn discriminant_of(&mut self, ty: Ty, index: u32) -> i128 {
        match *self.ev.cx.interner.kind(ty) {
            TyKind::Adt(AdtId::Enum(id), _) => {
                let variant = self.ev.cx.hir.enums[id].variants[index as usize];
                self.ev.cx.discriminant_for_variant(self.ev.q, variant)
            }
            _ => 0,
        }
    }

    /// The tag to write for variant `index` of a value of type `ty` and
    /// `layout` (rustc's `codegen_tag_value`): none for a single variant
    /// or the untagged one.
    pub(super) fn tag_value(
        &mut self,
        ty: Ty,
        layout: &Layout,
        index: u32,
    ) -> Result<Option<Tag>, Uninhabited> {
        if self.variant_layout(ty, layout, index).uninhabited {
            return Err(Uninhabited);
        }
        let Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            ..
        } = layout.variants
        else {
            let Variants::Single { index: only } = layout.variants else {
                unreachable!("an uninhabited layout is handled above")
            };
            assert_eq!(only, index, "a single variant is the one");
            return Ok(None);
        };
        let mask = unsigned_int_max(tag.size());
        let bits = match tag_encoding {
            TagEncoding::Direct => self.discriminant_of(ty, index) as u128 & mask,
            TagEncoding::Niche {
                untagged_variant,
                niche_variants: (start, _),
                niche_start,
            } => {
                if index == untagged_variant {
                    return Ok(None);
                }
                u128::from(index - start).wrapping_add(niche_start) & mask
            }
        };
        Ok(Some(Tag {
            field: tag_field as usize,
            scalar: tag,
            bits,
        }))
    }

    /// The layout of variant `index` of `layout`, of type `ty` (rustc's
    /// `for_variant`).
    pub(super) fn variant_layout(&mut self, ty: Ty, layout: &Layout, index: u32) -> Layout {
        let field_count = match *self.ev.cx.interner.kind(ty) {
            TyKind::Adt(AdtId::Enum(id), _) => {
                let variant = self.ev.cx.hir.enums[id].variants[index as usize];
                bluing_typeck::field_count(self.ev.cx.hir, FieldOwner::Variant(variant))
            }
            _ => layout.fields.count(),
        };
        layout.for_variant(index, field_count)
    }

    /// Pushes the bits of `tag`, a value of its scalar.
    pub(super) fn push_tag(&mut self, tag: &Tag) {
        let size = tag.scalar.size();
        (self.push_scalar(tag.scalar, Value::from_uint(tag.bits, size)))
            .expect("a tag is an integer");
    }

    /// Writes the tag of variant `index` into `place` (rustc's
    /// `codegen_set_discr`); a variant without values aborts.
    pub(super) fn set_discr(&mut self, place: &PlaceRef, index: u32) {
        match self.tag_value(place.ty, &place.layout, index) {
            Err(Uninhabited) => self.code.push(Instr::Unreachable),
            Ok(Some(tag)) => {
                let offset = place.layout.fields.offset(tag.field);
                let tag_place = self.tag_place(place, offset, tag.scalar);
                self.push_tag(&tag);
                self.store(&tag_place);
            }
            Ok(None) => {}
        }
    }

    /// The place of the tag `scalar` at `offset` in `place`. Its type is
    /// `place`'s, which only copies and slots read.
    fn tag_place(&mut self, place: &PlaceRef, offset: u64, scalar: Scalar) -> PlaceRef {
        PlaceRef {
            base: place.base,
            offset: place.offset + offset,
            ty: place.ty,
            align: super::place::restrict(place.align, offset),
            layout: std::rc::Rc::new(calc::scalar(scalar)),
        }
    }

    /// Pushes the discriminant of the value at `place`, an `isize`
    /// (rustc's `codegen_get_discr`).
    pub(super) fn push_discriminant(&mut self, place: &Place) -> Result<(), Unsupported> {
        let isize = self.ev.cx.interner.intern(TyKind::Int(IntTy::Isize));
        let cast_to = self.int_of(isize)?;
        let ty = place
            .ty(&self.body.local_decls, &mut self.ev.cx.interner)
            .ty;
        let ty = bluing_mir::mono::instance::monomorphize(self.ev, ty, self.substs);
        let layout = layout_of(self.ev, ty, self.substs);
        // No value has it: any discriminant.
        if layout.uninhabited {
            self.code.push(Instr::I32Const(0));
            return Ok(());
        }
        let (tag, tag_encoding, tag_field) = match layout.variants {
            Variants::Empty => unreachable!("an uninhabited value is handled above"),
            Variants::Single { index } => {
                let discr = self.discriminant_of(ty, index);
                self.code.push(Instr::I32Const(discr as i32));
                return Ok(());
            }
            Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                ..
            } => (tag, tag_encoding, tag_field as usize),
        };
        let offset = layout.fields.offset(tag_field);
        match self.memory_place(place)? {
            Some(place) => {
                let tag_place = self.tag_place(&place, offset, tag);
                self.load(&tag_place);
            }
            // An operand local: the tag is its value, or one of its pair.
            None => {
                let scalars = self.place_scalars(place)?;
                let part = if tag.size() == layout.size {
                    0
                } else {
                    usize::from(offset != 0)
                };
                for &index in &scalars[part] {
                    self.code.push(Instr::LocalGet(index));
                }
            }
        }
        let tag_int = tag_int(tag);
        let value = if tag_int.size == 16 {
            TagValue::Wide(self.pop_halves())
        } else {
            let local = self.new_local(if tag_int.wide() {
                ValType::I64
            } else {
                ValType::I32
            });
            self.code.push(Instr::LocalSet(local));
            TagValue::One(local)
        };
        match tag_encoding {
            TagEncoding::Direct => {
                // A `bool` tag is unsigned.
                self.push_tag_value(value);
                let source = Int {
                    size: tag_int.size,
                    signed: tag_int.signed && !crate::abi::is_bool(tag),
                };
                self.push_int_cast(source, cast_to);
            }
            TagEncoding::Niche {
                untagged_variant,
                niche_variants: (start, end),
                niche_start,
            } => {
                let niche = NicheTag {
                    value,
                    tag,
                    int: tag_int,
                    untagged_variant,
                    start,
                    end,
                    niche_start,
                };
                self.push_niche_discriminant(&niche, cast_to);
            }
        }
        Ok(())
    }

    /// Pushes the discriminant a niche-encoded tag says, as rustc's
    /// `codegen_get_discr` decodes it: a niched variant's index is the
    /// tag's distance from `niche_start` plus the first niched variant's,
    /// and any other tag is the untagged variant (variant indices are the
    /// discriminants, which niches need).
    fn push_niche_discriminant(&mut self, niche: &NicheTag, cast_to: Int) {
        let t = niche.int;
        let relative_max = niche.end - niche.start;
        let is_niche = self.new_local(ValType::I32);
        let tagged = self.new_local(if cast_to.wide() {
            ValType::I64
        } else {
            ValType::I32
        });
        let delta = if relative_max == 0 {
            // One niched variant: the tag is its niche value or not.
            self.push_tag_compare(niche.value, t, BinOp::Eq, false, niche.niche_start);
            self.code.push(Instr::LocalSet(is_niche));
            self.push_int_const(cast_to, u128::from(niche.start));
            self.code.push(Instr::LocalSet(tagged));
            0
        } else {
            let range = niche.tag.valid_range();
            let mask = unsigned_int_max(t.size);
            let niche_end = u128::from(relative_max).wrapping_add(niche.niche_start) & mask;
            let relative = self.tag_sub(niche.value, t, niche.niche_start);
            // Where the niche values are at one end of the valid range,
            // which does not wrap, one comparison of the tag tells them.
            let compare = if range.start <= range.end {
                Some(false)
            } else if sign_extend(range.start, t.size) <= sign_extend(range.end, t.size) {
                Some(true)
            } else {
                None
            };
            match compare {
                Some(signed) if niche.niche_start == range.start => {
                    self.push_tag_compare(niche.value, t, BinOp::Le, signed, niche_end);
                }
                Some(signed) => {
                    assert_eq!(niche_end, range.end, "the niche ends the valid range");
                    self.push_tag_compare(niche.value, t, BinOp::Ge, signed, niche.niche_start);
                }
                None => {
                    let max = u128::from(relative_max);
                    self.push_tag_compare(relative, t, BinOp::Le, false, max);
                }
            }
            self.code.push(Instr::LocalSet(is_niche));
            self.push_tag_value(relative);
            let unsigned = Int {
                size: t.size,
                signed: false,
            };
            self.push_int_cast(unsigned, cast_to);
            self.code.push(Instr::LocalSet(tagged));
            niche.start
        };
        self.code.push(Instr::LocalGet(tagged));
        if delta != 0 {
            self.push_int_const(cast_to, u128::from(delta));
            self.code.push(Instr::Num(if cast_to.wide() {
                Num::I64Add
            } else {
                Num::I32Add
            }));
        }
        self.push_int_const(cast_to, u128::from(niche.untagged_variant));
        self.code.push(Instr::LocalGet(is_niche));
        self.code.push(Instr::Select);
    }

    /// Pushes `bits` as a value of `int` (at most 64 bits), extended as
    /// its signedness says.
    fn push_int_const(&mut self, int: Int, bits: u128) {
        let value = extend_bits(bits, int.size, int.signed);
        self.code.push(if int.wide() {
            Instr::I64Const(value as i64)
        } else {
            Instr::I32Const(value as i32)
        });
    }

    /// Pushes whether the tag `value`, of `t`, is `op` (`==` or an
    /// ordering) to `bits`, both as `signed` integers of the tag's width.
    fn push_tag_compare(&mut self, value: TagValue, t: Int, op: BinOp, signed: bool, bits: u128) {
        let as_signed = Int {
            size: t.size,
            signed,
        };
        match value {
            TagValue::Wide(halves) => {
                let other = self.wide_const(bits);
                if op == BinOp::Eq {
                    self.code.extend([
                        Instr::LocalGet(halves.lo),
                        Instr::LocalGet(other.lo),
                        Instr::Num(Num::I64Eq),
                        Instr::LocalGet(halves.hi),
                        Instr::LocalGet(other.hi),
                        Instr::Num(Num::I64Eq),
                        Instr::Num(Num::I32And),
                    ]);
                } else {
                    self.push_order(op, signed, halves, other);
                }
            }
            TagValue::One(local) => {
                self.code.push(Instr::LocalGet(local));
                // Held extended as the tag's signedness says: as `signed`'s.
                if t.size < 4 {
                    self.extend_narrow(as_signed);
                }
                self.push_int_const(as_signed, bits);
                let num = match (op, signed, t.wide()) {
                    (BinOp::Eq, _, false) => Num::I32Eq,
                    (BinOp::Le, false, false) => Num::I32LeU,
                    (BinOp::Le, true, false) => Num::I32LeS,
                    (BinOp::Ge, false, false) => Num::I32GeU,
                    (BinOp::Ge, true, false) => Num::I32GeS,
                    (BinOp::Eq, _, true) => Num::I64Eq,
                    (BinOp::Le, false, true) => Num::I64LeU,
                    (BinOp::Le, true, true) => Num::I64LeS,
                    (BinOp::Ge, false, true) => Num::I64GeU,
                    (BinOp::Ge, true, true) => Num::I64GeS,
                    _ => unreachable!("a tag is compared by `==`, `<=` or `>=`"),
                };
                self.code.push(Instr::Num(num));
            }
        }
    }

    /// The tag `value`, of `t`, less `bits`, wrapping at the tag's width,
    /// unsigned, in new locals.
    fn tag_sub(&mut self, value: TagValue, t: Int, bits: u128) -> TagValue {
        match value {
            TagValue::Wide(halves) => {
                let other = self.wide_const(bits);
                self.push_sub(halves, other);
                TagValue::Wide(self.pop_halves())
            }
            TagValue::One(local) => {
                let unsigned = Int {
                    size: t.size,
                    signed: false,
                };
                self.code.push(Instr::LocalGet(local));
                self.push_int_const(unsigned, bits);
                self.code
                    .push(Instr::Num(if t.wide() { Num::I64Sub } else { Num::I32Sub }));
                if t.size < 4 {
                    self.extend_narrow(unsigned);
                }
                let result = self.new_local(if t.wide() { ValType::I64 } else { ValType::I32 });
                self.code.push(Instr::LocalSet(result));
                TagValue::One(result)
            }
        }
    }

    /// The 128-bit `bits` in new locals.
    fn wide_const(&mut self, bits: u128) -> Halves {
        self.code.push(Instr::I64Const(bits as u64 as i64));
        self.code.push(Instr::I64Const((bits >> 64) as u64 as i64));
        self.pop_halves()
    }

    fn push_tag_value(&mut self, value: TagValue) {
        match value {
            TagValue::One(local) => self.code.push(Instr::LocalGet(local)),
            TagValue::Wide(halves) => {
                self.code.push(Instr::LocalGet(halves.lo));
                self.code.push(Instr::LocalGet(halves.hi));
            }
        }
    }
}

/// The integer a tag is read as: a pointer's an unsigned address.
fn tag_int(tag: Scalar) -> Int {
    match tag.primitive() {
        Primitive::Int(integer, signed) => Int {
            size: integer.size(),
            signed,
        },
        Primitive::Pointer => Int {
            size: 4,
            signed: false,
        },
        Primitive::Float(_) => unreachable!("a tag is an integer"),
    }
}

/// `bits`, `size` bytes wide, extended to 128 bits as `signed` says.
pub(super) fn extend_bits(bits: u128, size: u64, signed: bool) -> u128 {
    if signed {
        sign_extend(bits, size) as u128
    } else {
        bits & unsigned_int_max(size)
    }
}
