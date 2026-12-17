//! Constants as code generation needs them: rustc's `eval_mir_constant`,
//! then `OperandRef::from_const` (`from_const_alloc`, which reads each
//! scalar of a value in memory, an uninitialized one as poison).

use bluing_ty::layout::abi::align_to;
use bluing_ty::layout::{BackendRepr, Layout};
use bluing_ty::ty::Substs;

use super::Evaluator;
use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::operand::Op;
use super::value::{AllocId, Immediate, Scalar};
use crate::mir::Constant;

/// A constant's value for code generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstOperand {
    /// The value of a scalar or scalar pair layout: each scalar (none for a
    /// zero-sized value), `None` where its bytes are not initialized
    /// (rustc's poison: any value), its pointers pointing into global
    /// memory.
    Scalars(Vec<Option<Scalar>>),
    /// The value of a layout in memory: the global memory holding it.
    Memory(AllocId),
}

/// The number of scalars `layout`'s values are.
fn scalar_count(layout: &Layout) -> usize {
    match layout.backend_repr {
        BackendRepr::Scalar(_) => 1,
        BackendRepr::ScalarPair(..) => 2,
        BackendRepr::Memory { .. } => 0,
    }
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
            Op::Imm(imm, _, layout) => Ok(ConstOperand::Scalars(match imm {
                Immediate::Scalar(a) => vec![Some(a)],
                Immediate::ScalarPair(a, b) => vec![Some(a), Some(b)],
                Immediate::Uninit => vec![None; scalar_count(&layout)],
            })),
            Op::Place(place) => {
                let align = place.layout.align;
                let scalars = match place.layout.backend_repr {
                    BackendRepr::Scalar(a) => vec![(a, 0)],
                    BackendRepr::ScalarPair(a, b) => {
                        vec![(a, 0), (b, align_to(a.size(), b.align()))]
                    }
                    BackendRepr::Memory { .. } if place.layout.is_zst() => Vec::new(),
                    BackendRepr::Memory { .. } => {
                        let provenance = place.ptr.provenance.expect("a constant is in memory");
                        assert_eq!(place.ptr.offset, 0, "a constant starts its memory");
                        return Ok(ConstOperand::Memory(provenance.alloc));
                    }
                };
                let mut values = Vec::new();
                for (scalar, offset) in scalars {
                    let ptr = place.ptr.wrapping_offset(offset);
                    let align = scalar.align().min(align);
                    values.push(match interp.read_scalar_at(ptr, scalar.size(), align) {
                        Ok(value) => Some(value),
                        Err(EvalError::Uninit { .. }) => None,
                        Err(error) => return Err(error),
                    });
                }
                Ok(ConstOperand::Scalars(values))
            }
        }
    }
}
