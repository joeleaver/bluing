//! Constants as code generation needs them: rustc's `eval_mir_constant`,
//! then `OperandRef::from_const`.

use bluing_ty::layout::BackendRepr;
use bluing_ty::ty::Substs;

use super::Evaluator;
use super::error::EvalResult;
use super::frame::Interp;
use super::operand::Op;
use super::value::{AllocId, Immediate};
use crate::mir::Constant;

/// A constant's value for code generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstOperand {
    /// The value of a scalar or scalar pair layout (or of none, for a
    /// zero-sized one), whose pointers point into global memory.
    Immediate(Immediate),
    /// The value of a layout in memory: the global memory holding it.
    Memory(AllocId),
}

impl Evaluator<'_, '_> {
    /// The value of `constant` in a body running with `substs`. Collection
    /// has evaluated the body's constants, so they do not fail.
    pub fn eval_mir_constant(
        &mut self,
        constant: &Constant,
        substs: Substs,
    ) -> EvalResult<ConstOperand> {
        let mut interp = Interp::new(self);
        let op = interp.eval_constant_with(constant, substs)?;
        match op {
            Op::Imm(imm, ..) => Ok(ConstOperand::Immediate(imm)),
            Op::Place(place) => match place.layout.backend_repr {
                BackendRepr::Scalar(_) | BackendRepr::ScalarPair(..) => {
                    Ok(ConstOperand::Immediate(interp.read_immediate_from(&place)?))
                }
                BackendRepr::Memory { .. } if place.layout.is_zst() => {
                    Ok(ConstOperand::Immediate(Immediate::Uninit))
                }
                BackendRepr::Memory { .. } => {
                    let provenance = place.ptr.provenance.expect("a constant is in memory");
                    assert_eq!(place.ptr.offset, 0, "a constant starts its memory");
                    Ok(ConstOperand::Memory(provenance.alloc))
                }
            },
        }
    }
}
