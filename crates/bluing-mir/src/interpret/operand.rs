//! Operands: values in places or constants, read as immediates (as the
//! layout's scalar or scalar pair says) or copied whole, and written to
//! places.

use std::rc::Rc;

use bluing_ty::layout::{BackendRepr, Layout, Primitive, Scalar as ScalarLayout};
use bluing_ty::ty::{Const, Substs, Ty};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::memory::Allocation;
use super::place::Place;
use super::value::{Immediate, Pointer, Provenance, Scalar};
use crate::mir::{ConstDef, Constant, ConstantValue, Operand};

/// A value: immediate, or in memory.
#[derive(Clone, Debug)]
pub enum Op {
    Imm(Immediate, Ty, Rc<Layout>),
    Place(Place),
}

impl Op {
    pub fn ty(&self) -> Ty {
        match self {
            Op::Imm(_, ty, _) => *ty,
            Op::Place(place) => place.ty,
        }
    }

    pub fn layout(&self) -> &Rc<Layout> {
        match self {
            Op::Imm(_, _, layout) => layout,
            Op::Place(place) => &place.layout,
        }
    }
}

impl Interp<'_, '_, '_> {
    pub fn eval_operand(&mut self, operand: &Operand) -> EvalResult<Op> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(Op::Place(self.eval_place(place)?)),
            Operand::Constant(constant) => self.eval_constant(constant),
        }
    }

    fn eval_constant(&mut self, constant: &Constant) -> EvalResult<Op> {
        let substs = self.frame().substs;
        self.eval_constant_with(constant, substs)
    }

    /// `constant`'s value in a body running with `substs`.
    pub(crate) fn eval_constant_with(
        &mut self,
        constant: &Constant,
        frame_substs: Substs,
    ) -> EvalResult<Op> {
        let ty = self.monomorphize_with(constant.ty, frame_substs);
        let layout = self.layout_of(ty)?;
        let imm = |imm: Immediate| Ok(Op::Imm(imm, ty, layout.clone()));
        match &constant.value {
            &ConstantValue::Scalar(bits) => {
                imm(Immediate::Scalar(Scalar::from_uint(bits, layout.size)))
            }
            ConstantValue::ZeroSized => imm(Immediate::Uninit),
            // As rustc's: a string's pointer is immutable, a byte string's
            // (a scalar) is not.
            ConstantValue::Str(text) => {
                let bytes = text.as_bytes().to_vec();
                let len = bytes.len() as u64;
                let mut ptr = self.global_bytes(bytes);
                ptr.provenance = ptr.provenance.map(Provenance::as_immutable);
                imm(Immediate::ScalarPair(
                    Scalar::Ptr(ptr),
                    Scalar::from_uint(u128::from(len), 4),
                ))
            }
            ConstantValue::ByteStr(bytes) => {
                let ptr = self.global_bytes(bytes.clone());
                imm(Immediate::Scalar(Scalar::Ptr(ptr)))
            }
            &ConstantValue::Unevaluated {
                def: ConstDef::Anon(id),
                ..
            } => {
                let bits = self.ev.eval_anon_bits(id)?;
                imm(Immediate::Scalar(Scalar::from_uint(bits, layout.size)))
            }
            &ConstantValue::Unevaluated {
                def: ConstDef::Item(id),
                substs,
            } => {
                let substs = self.monomorphize_substs_with(substs, frame_substs);
                let value = self.ev.eval_const(id, substs)?;
                let provenance = Provenance::new(value.alloc);
                Ok(Op::Place(Place {
                    ptr: Pointer::new(provenance, 0),
                    meta: None,
                    ty,
                    layout,
                }))
            }
            &ConstantValue::Promoted {
                owner,
                index,
                substs,
            } => {
                let substs = self.monomorphize_substs_with(substs, frame_substs);
                let value = self.ev.eval_promoted(owner, index, substs)?;
                let provenance = Provenance::new(value.alloc);
                Ok(Op::Place(Place {
                    ptr: Pointer::new(provenance, 0),
                    meta: None,
                    ty,
                    layout,
                }))
            }
            ConstantValue::Ty(value) => {
                let value = self.monomorphize_const_with(*value, frame_substs)?;
                imm(Immediate::Scalar(Scalar::from_uint(value, layout.size)))
            }
            &ConstantValue::StaticRef(id) => {
                let alloc = self.ev.q.eval.globals.static_alloc(id);
                let ptr = Pointer::new(Provenance::new(alloc), 0);
                imm(Immediate::Scalar(Scalar::Ptr(ptr)))
            }
        }
    }

    /// Evaluates `constant`, which the current frame's body requires, for
    /// the frame's generic arguments.
    pub fn eval_required_const(&mut self, constant: &Constant) -> EvalResult<()> {
        match constant.value {
            ConstantValue::Unevaluated {
                def: ConstDef::Item(id),
                substs,
            } => {
                let substs = self.monomorphize_substs(substs);
                self.ev.eval_const(id, substs)?;
            }
            ConstantValue::Unevaluated {
                def: ConstDef::Anon(id),
                ..
            } => {
                self.ev.eval_anon_bits(id)?;
            }
            ConstantValue::Promoted {
                owner,
                index,
                substs,
            } => {
                let substs = self.monomorphize_substs(substs);
                self.ev.eval_promoted(owner, index, substs)?;
            }
            ConstantValue::Ty(value) => {
                self.monomorphize_const(value)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// Bytes in new immutable global memory.
    pub(crate) fn global_bytes(&mut self, bytes: Vec<u8>) -> Pointer {
        let alloc = self
            .ev
            .q
            .eval
            .globals
            .insert(Allocation::from_bytes(bytes, 1));
        Pointer::new(Provenance::new(alloc), 0)
    }

    pub fn monomorphize_substs(&mut self, substs: Substs) -> Substs {
        let frame_substs = self.frame().substs;
        self.monomorphize_substs_with(substs, frame_substs)
    }

    fn monomorphize_substs_with(&mut self, substs: Substs, frame_substs: Substs) -> Substs {
        let args = self.ev.cx.interner.args(substs).to_vec();
        let args = args
            .into_iter()
            .map(|arg| match arg {
                bluing_ty::ty::GenericArg::Ty(ty) => {
                    bluing_ty::ty::GenericArg::Ty(self.monomorphize_with(ty, frame_substs))
                }
                bluing_ty::ty::GenericArg::Const(Const::Param(index)) => {
                    self.ev.cx.interner.args(frame_substs)[index.0 as usize]
                }
                other => other,
            })
            .collect();
        self.ev.cx.interner.substs(args)
    }

    /// The value of a type system constant in the current frame.
    pub fn monomorphize_const(&mut self, value: Const) -> EvalResult<u128> {
        let substs = self.frame().substs;
        self.monomorphize_const_with(value, substs)
    }

    fn monomorphize_const_with(&mut self, value: Const, substs: Substs) -> EvalResult<u128> {
        match value {
            Const::Value(value) => Ok(value),
            Const::Param(index) => match self.ev.cx.interner.args(substs)[index.0 as usize] {
                bluing_ty::ty::GenericArg::Const(Const::Value(value)) => Ok(value),
                _ => Err(EvalError::TooGeneric),
            },
            // Type checking evaluated it unless it depends on parameters.
            Const::Unevaluated(_) => Err(EvalError::TooGeneric),
            Const::Infer(_) | Const::Error => unreachable!("evaluated code has no errors"),
        }
    }

    /// Reads `op` as an immediate (a value whose layout is in memory has
    /// none).
    pub fn read_immediate(&mut self, op: &Op) -> EvalResult<Immediate> {
        match op {
            Op::Imm(imm, ..) => Ok(*imm),
            Op::Place(place) => self.read_immediate_from(place),
        }
    }

    pub fn read_immediate_from(&mut self, place: &Place) -> EvalResult<Immediate> {
        let align = place.layout.align;
        match place.layout.backend_repr {
            BackendRepr::Scalar(scalar) => {
                let value = self.read_scalar_at(place.ptr, scalar.size(), align)?;
                Ok(Immediate::Scalar(as_primitive(value, scalar)?))
            }
            BackendRepr::ScalarPair(a, b) => {
                let b_offset = bluing_ty::layout::abi::align_to(a.size(), b.align());
                let first = self.read_scalar_at(place.ptr, a.size(), align)?;
                let second = self.read_scalar_at(
                    place.ptr.wrapping_offset(b_offset),
                    b.size(),
                    b.align().min(align),
                )?;
                Ok(Immediate::ScalarPair(
                    as_primitive(first, a)?,
                    as_primitive(second, b)?,
                ))
            }
            BackendRepr::Memory { .. } => {
                // A zero-sized value reads nothing, but its place must be
                // valid.
                let size = self.size_of(place)?;
                if size == 0 {
                    self.check_access(place.ptr, 0, align)?;
                    return Ok(Immediate::Uninit);
                }
                unreachable!("a value in memory is not an immediate")
            }
        }
    }

    pub fn read_scalar(&mut self, op: &Op) -> EvalResult<Scalar> {
        match self.read_immediate(op)? {
            Immediate::Scalar(scalar) => Ok(scalar),
            other => unreachable!("a scalar, not {other:?}"),
        }
    }

    pub fn read_scalar_from(&mut self, place: &Place) -> EvalResult<Scalar> {
        self.read_scalar(&Op::Place(place.clone()))
    }

    /// The integer `scalar` is (a pointer cannot be one at compile time).
    pub fn scalar_to_bits(&self, scalar: Scalar) -> EvalResult<u128> {
        match scalar {
            Scalar::Int { bits, .. } => Ok(bits),
            Scalar::Ptr(_) => Err(EvalError::PointerAsInt),
        }
    }

    pub fn scalar_to_u64(&self, scalar: Scalar) -> EvalResult<u64> {
        Ok(self.scalar_to_bits(scalar)? as u64)
    }

    /// Writes `imm` (of `place`'s layout) to `place`.
    pub fn write_immediate(&mut self, imm: Immediate, place: &Place) -> EvalResult<()> {
        let align = place.layout.align;
        match (imm, place.layout.backend_repr) {
            (Immediate::Scalar(scalar), BackendRepr::Scalar(_)) => {
                self.write_scalar_at(place.ptr, scalar, align)
            }
            (Immediate::ScalarPair(first, second), BackendRepr::ScalarPair(a, b)) => {
                let b_offset = bluing_ty::layout::abi::align_to(a.size(), b.align());
                self.write_scalar_at(place.ptr, first, align)?;
                self.write_scalar_at(
                    place.ptr.wrapping_offset(b_offset),
                    second,
                    b.align().min(align),
                )
            }
            (Immediate::Uninit, _) => {
                let size = place.layout.size;
                self.write_uninit_at(place.ptr, size, align)
            }
            (imm, repr) => unreachable!("writing {imm:?} to a place of {repr:?}"),
        }
    }

    pub fn write_scalar(&mut self, scalar: Scalar, place: &Place) -> EvalResult<()> {
        self.write_immediate(Immediate::Scalar(scalar), place)
    }

    /// Copies `op` to `dest`.
    pub fn copy_op(&mut self, op: &Op, dest: &Place) -> EvalResult<()> {
        match op {
            Op::Imm(imm, ..) => self.write_immediate(*imm, dest),
            Op::Place(src) => {
                // Scalars are read and written as such, so their bytes
                // must be initialized; other values (also scalars that may
                // be uninitialized, as in an enum's variant) are copied byte
                // by byte.
                let initialized =
                    |scalar: ScalarLayout| matches!(scalar, ScalarLayout::Initialized { .. });
                let immediate = match src.layout.backend_repr {
                    BackendRepr::Scalar(a) => initialized(a),
                    BackendRepr::ScalarPair(a, b) => initialized(a) && initialized(b),
                    BackendRepr::Memory { .. } => false,
                };
                if immediate {
                    let imm = self.read_immediate_from(src)?;
                    return self.write_immediate(imm, dest);
                }
                let size = self.size_of(src)?;
                self.copy_bytes(src.ptr, src.layout.align, dest.ptr, dest.layout.align, size)
            }
        }
    }
}

/// `value` read as a scalar of `layout`: a pointer is not an integer or a
/// float.
fn as_primitive(value: Scalar, layout: ScalarLayout) -> EvalResult<Scalar> {
    match (value, layout.primitive()) {
        (Scalar::Ptr(_), Primitive::Int(..) | Primitive::Float(_)) => Err(EvalError::PointerAsInt),
        _ => Ok(value),
    }
}
