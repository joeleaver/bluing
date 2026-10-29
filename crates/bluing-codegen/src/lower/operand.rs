//! Operands: the values of locals and their fields, and constants, pushed
//! as wasm values. Pushing one only reads, so it may be done twice.
//!
//! An integer narrower than 32 bits is held in an `i32` extended to 32
//! bits as its type's signedness says, so that comparing or widening it
//! needs nothing more.

use bluing_mir::interpret::{ConstOperand, Immediate, Pointer, Scalar as Value};
use bluing_mir::mir::{Constant, Operand, Place, PlaceElem};
use bluing_ty::layout::{BackendRepr, FieldsShape, Integer, Primitive, Scalar};
use bluing_ty::ty::FloatTy;

use super::Unsupported;
use super::analyze::{layout_of, variant_index};
use super::function::{FunctionCx, LocalRef, scalars_of};
use crate::wasm::instr::Instr;

impl FunctionCx<'_, '_, '_> {
    /// Pushes the value of `operand`.
    pub fn push_operand(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                for index in self.place_scalars(place)?.into_iter().flatten() {
                    self.code.push(Instr::LocalGet(index));
                }
                Ok(())
            }
            Operand::Constant(constant) => self.push_constant(constant),
        }
    }

    /// The wasm locals of the scalars of `place`'s value, which is a local
    /// that is an operand or a field of one (rustc's
    /// `maybe_codegen_consume_direct`).
    pub fn place_scalars(&mut self, place: &Place) -> Result<Vec<Vec<u32>>, Unsupported> {
        let (mut layout, mut scalars) = match self.locals[place.local.index()].clone() {
            LocalRef::Zst => return Ok(Vec::new()),
            LocalRef::Operand { layout, scalars } => (layout, scalars),
            LocalRef::Unused => unreachable!("a local read is defined"),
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
                PlaceElem::Deref => return Err(Unsupported::new("dereferences")),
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
        let ConstOperand::Immediate(imm) = value else {
            return Err(Unsupported::new("constants in memory"));
        };
        let values = match imm {
            Immediate::Uninit => Vec::new(),
            Immediate::Scalar(a) => vec![a],
            Immediate::ScalarPair(a, b) => vec![a, b],
        };
        for (scalar, value) in scalars_of(&layout).into_iter().zip(values) {
            self.push_scalar(scalar, value)?;
        }
        Ok(())
    }

    /// Pushes `value`, a scalar of layout `scalar`.
    fn push_scalar(&mut self, scalar: Scalar, value: Value) -> Result<(), Unsupported> {
        let bits = match value {
            Value::Int { bits, .. } => bits,
            // A pointer to a function is its table slot.
            Value::Ptr(Pointer {
                provenance: Some(provenance),
                offset: 0,
            }) if let Some(slot) = self.function_slot(provenance.alloc) => u128::from(slot),
            Value::Ptr(_) => return Err(Unsupported::new("pointers into memory")),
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
        Ok(())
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
