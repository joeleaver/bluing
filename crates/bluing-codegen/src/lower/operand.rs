//! Operands: the values of locals and their fields, and constants, pushed
//! as wasm values. Pushing one only reads, so it may be done twice.
//!
//! An integer narrower than 32 bits is held in an `i32` extended to 32
//! bits as its type's signedness says, so that comparing or widening it
//! needs nothing more.

use bluing_mir::interpret::{ConstOperand, Pointer, Scalar as Value};
use bluing_mir::mir::{Constant, Operand, Place, PlaceElem};
use bluing_ty::layout::{BackendRepr, FieldsShape, Integer, Primitive, Scalar};
use bluing_ty::ty::FloatTy;

use super::Unsupported;
use super::analyze::{is_operand_layout, layout_of, variant_index};
use super::fn_ptr::function_slot;
use super::function::{FunctionCx, LocalRef, scalars_of};
use crate::abi::{ValType, primitive_vals};
use crate::wasm::instr::Instr;

impl FunctionCx<'_, '_, '_> {
    /// Pushes the value of `operand`.
    pub fn push_operand(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                if let Some(place) = self.memory_place(place)? {
                    if place.layout.is_zst() {
                        return Ok(());
                    }
                    assert!(
                        is_operand_layout(&place.layout),
                        "a value in memory is copied, not pushed"
                    );
                    self.load(&place);
                    return Ok(());
                }
                for index in self.place_scalars(place)?.into_iter().flatten() {
                    self.code.push(Instr::LocalGet(index));
                }
                Ok(())
            }
            Operand::Constant(constant) => self.push_constant(constant),
        }
    }

    /// Pushes a reference or raw pointer to `place` (`&place`,
    /// `&raw place`): its address, and an unsized place's metadata.
    pub fn push_reference(&mut self, place: &Place) -> Result<(), Unsupported> {
        let place = (self.memory_place(place)?).expect("a place borrowed is in memory");
        self.push_address(&place);
        if let Some(meta) = place.meta {
            self.code.push(Instr::LocalGet(meta));
        }
        Ok(())
    }

    /// The wasm locals of the scalars of `place`'s value, which is a local
    /// that is an operand or a field of one (rustc's
    /// `maybe_codegen_consume_direct`).
    pub fn place_scalars(&mut self, place: &Place) -> Result<Vec<Vec<u32>>, Unsupported> {
        let (mut layout, mut scalars) = match self.locals[place.local.index()].clone() {
            LocalRef::Zst => return Ok(Vec::new()),
            LocalRef::Operand { layout, scalars } => (layout, scalars),
            LocalRef::Unused => unreachable!("a local read is defined"),
            LocalRef::Place(_) => unreachable!("a place in memory is read by `load`"),
        };
        for elem in &place.projection {
            match *elem {
                PlaceElem::Field(field, ty) => {
                    let field_layout = layout_of(self.ev, ty, self.substs);
                    scalars = if field_layout.is_zst() {
                        Vec::new()
                    } else if field_layout.size == layout.size {
                        // The whole value: a field next to zero-sized ones.
                        scalars
                    } else {
                        let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
                            unreachable!("a pair's fields are at offsets")
                        };
                        assert!(
                            matches!(layout.backend_repr, BackendRepr::ScalarPair(..))
                                && matches!(field_layout.backend_repr, BackendRepr::Scalar(_)),
                            "an operand's smaller field is one of its pair"
                        );
                        let half = usize::from(offsets[field] != 0);
                        vec![scalars[half].clone()]
                    };
                    layout = field_layout;
                }
                PlaceElem::Downcast(variant) => {
                    let index = variant_index(self.ev, variant);
                    assert!(
                        matches!(layout.variants, bluing_ty::layout::Variants::Single { index: only } if only == index),
                        "an operand is downcast to its one variant"
                    );
                }
                PlaceElem::Deref => unreachable!("a place through a pointer is in memory"),
                PlaceElem::Index(_)
                | PlaceElem::ConstantIndex { .. }
                | PlaceElem::Subslice { .. } => {
                    unreachable!("an operand local is not indexed")
                }
            }
        }
        Ok(scalars)
    }

    fn push_constant(&mut self, constant: &Constant) -> Result<(), Unsupported> {
        let layout = layout_of(self.ev, constant.ty, self.substs);
        let value = (self.ev.eval_mir_constant(constant, self.substs))
            .expect("collection evaluated the constants of the code it collected");
        let ConstOperand::Scalars(values) = value else {
            unreachable!("a constant in memory is copied, not pushed")
        };
        let scalars = scalars_of(&layout);
        assert_eq!(scalars.len(), values.len(), "a constant's scalars");
        for (scalar, value) in scalars.into_iter().zip(values) {
            match value {
                Some(value) => self.push_scalar(scalar, value),
                // Not initialized: any value (no valid program reads it).
                None => self.push_poison_scalar(scalar),
            }
        }
        Ok(())
    }

    /// Pushes any value of `scalar` (rustc's poison): what no valid
    /// program reads.
    pub(super) fn push_poison_scalar(&mut self, scalar: Scalar) {
        for ty in primitive_vals(scalar.primitive()) {
            self.code.push(match ty {
                ValType::I32 => Instr::I32Const(0),
                ValType::I64 => Instr::I64Const(0),
                ValType::F32 => Instr::F32Const(0),
                ValType::F64 => Instr::F64Const(0),
            });
        }
    }

    /// Pushes any value of `layout`, a scalar or pair.
    pub(super) fn push_poison(&mut self, layout: &bluing_ty::layout::Layout) {
        for scalar in scalars_of(layout) {
            self.push_poison_scalar(scalar);
        }
    }

    /// Pushes `value`, a scalar of layout `scalar`.
    pub(super) fn push_scalar(&mut self, scalar: Scalar, value: Value) {
        let bits = match value {
            Value::Int { bits, .. } => bits,
            // A pointer to a function is its table slot; one into global
            // memory, its address there (as the data's relocations).
            Value::Ptr(Pointer {
                provenance: Some(provenance),
                offset,
            }) => {
                let base = match function_slot(self.ev, self.functions, provenance.alloc) {
                    Some(slot) => slot,
                    None => (self.memory).address(&self.ev.q.eval.globals, provenance.alloc),
                };
                let offset = u32::try_from(offset).expect("an offset fits wasm32");
                u128::from(base.wrapping_add(offset))
            }
            // An address without provenance.
            Value::Ptr(Pointer {
                provenance: None,
                offset,
            }) => u128::from(offset),
        };
        match scalar.primitive() {
            Primitive::Int(Integer::I8 | Integer::I16 | Integer::I32, _) | Primitive::Pointer => {
                let value = extend(scalar.primitive(), bits);
                self.code.push(Instr::I32Const(value as i32));
            }
            Primitive::Int(Integer::I64, _) => self.code.push(Instr::I64Const(bits as i64)),
            Primitive::Int(Integer::I128, _) => {
                self.code.push(Instr::I64Const(bits as u64 as i64));
                self.code.push(Instr::I64Const((bits >> 64) as u64 as i64));
            }
            Primitive::Float(FloatTy::F32) => self.code.push(Instr::F32Const(bits as u32)),
            Primitive::Float(FloatTy::F64) => self.code.push(Instr::F64Const(bits as u64)),
        }
    }
}

/// `bits`, of an integer or pointer `primitive` truncated to its size,
/// extended as its signedness says.
pub(super) fn extend(primitive: Primitive, bits: u128) -> i128 {
    match primitive {
        Primitive::Int(integer, true) => {
            let shift = 128 - integer.size() * 8;
            ((bits << shift) as i128) >> shift
        }
        _ => bits as i128,
    }
}
