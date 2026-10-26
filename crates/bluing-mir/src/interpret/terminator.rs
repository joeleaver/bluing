//! What terminators do: jumps, switches, assertions (whose failures are
//! the evaluation's errors), returns and calls: of `const fn`s, by their
//! MIR, and of constructors, which build their value. Drops left in a
//! constant are of values that need none.

use bluing_hir::body::BodyOwner;
use bluing_ty::ty::{CallableId, TyKind};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::operand::Op;
use super::place::Place;
use crate::mir::{AssertKind, BasicBlock, BinOp, Operand, TerminatorKind};

impl Interp<'_, '_, '_> {
    pub fn terminator(&mut self, kind: &TerminatorKind) -> EvalResult<()> {
        match kind {
            &TerminatorKind::Goto { target }
            | &TerminatorKind::FalseEdge {
                real_target: target,
                ..
            }
            | &TerminatorKind::FalseUnwind {
                real_target: target,
                ..
            }
            | &TerminatorKind::Drop { target, .. } => self.go_to(target),
            TerminatorKind::SwitchInt { discr, targets } => {
                let op = self.eval_operand(discr)?;
                let scalar = self.read_scalar(&op)?;
                let bits = self.scalar_to_bits(scalar)?;
                let target = targets
                    .values
                    .iter()
                    .find(|(value, _)| *value == bits)
                    .map_or(targets.otherwise, |(_, block)| *block);
                self.go_to(target);
            }
            TerminatorKind::Return => self.pop_frame()?,
            TerminatorKind::Unreachable => return Err(EvalError::Unreachable),
            TerminatorKind::UnwindResume => unreachable!("evaluation never unwinds"),
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
                ..
            } => {
                let op = self.eval_operand(cond)?;
                let value = self.read_scalar(&op)?;
                if (self.scalar_to_bits(value)? != 0) != *expected {
                    return Err(self.assert_error(msg)?);
                }
                self.go_to(*target);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                let func = self.eval_operand(func)?;
                let dest = self.eval_place(destination)?;
                self.call(&func, args, dest, *target)?;
            }
        }
        Ok(())
    }

    fn go_to(&mut self, target: BasicBlock) {
        let frame = self.frame_mut();
        frame.block = target;
        frame.statement = 0;
    }

    /// The error of a failed assertion, with its operands' values.
    fn assert_error(&mut self, msg: &AssertKind) -> EvalResult<EvalError> {
        Ok(match msg {
            AssertKind::BoundsCheck { len, index } => {
                let len = self.operand_u64(len)?;
                let index = self.operand_u64(index)?;
                EvalError::BoundsCheck { len, index }
            }
            AssertKind::Overflow(op, lhs, rhs) => {
                let lhs_text = self.const_int_text(lhs)?;
                let rhs_text = self.const_int_text(rhs)?;
                match op {
                    BinOp::Shl | BinOp::Shr => EvalError::ShiftOverflow {
                        left: *op == BinOp::Shl,
                        amount: rhs_text,
                    },
                    _ => EvalError::Overflow {
                        op: binop_symbol(*op),
                        lhs: lhs_text,
                        rhs: rhs_text,
                    },
                }
            }
            AssertKind::OverflowNeg(operand) => {
                EvalError::OverflowNeg(self.const_int_text(operand)?)
            }
            AssertKind::DivisionByZero(operand) => {
                EvalError::DivisionByZero(self.const_int_text(operand)?)
            }
            AssertKind::RemainderByZero(operand) => {
                EvalError::RemainderByZero(self.const_int_text(operand)?)
            }
        })
    }

    fn operand_u64(&mut self, operand: &Operand) -> EvalResult<u64> {
        let op = self.eval_operand(operand)?;
        let scalar = self.read_scalar(&op)?;
        self.scalar_to_u64(scalar)
    }

    /// An integer operand as rustc prints it in messages: `u8::MAX`,
    /// `1_i32`.
    fn const_int_text(&mut self, operand: &Operand) -> EvalResult<String> {
        let op = self.eval_operand(operand)?;
        let scalar = self.read_scalar(&op)?;
        let bits = self.scalar_to_bits(scalar)?;
        Ok(super::operator::int_text(
            &self.ev.cx.interner,
            op.ty(),
            bits,
        ))
    }

    /// Calls `func` with `args`, its result going to `dest`.
    fn call(
        &mut self,
        func: &Op,
        args: &[Operand],
        dest: Place,
        target: Option<BasicBlock>,
    ) -> EvalResult<()> {
        let (callable, substs) = match self.ev.cx.interner.kind(func.ty()).clone() {
            TyKind::FnDef(callable, substs) => (callable, substs),
            TyKind::FnPtr(_) => {
                // Calling a function pointer is not allowed in constant
                // contexts (const checking rejected it).
                unreachable!("const checking rejects calls of function pointers")
            }
            other => unreachable!("a call of {other:?}"),
        };
        let substs = self.monomorphize_substs(substs);
        let values: Vec<Op> = args
            .iter()
            .map(|arg| self.eval_operand(arg))
            .collect::<EvalResult<_>>()?;
        match callable {
            CallableId::Fn(id) => {
                let owner = BodyOwner::Fn(id);
                let Some(body) = self.ev.body(owner) else {
                    let name = self.ev.cx.hir.functions[id].name.to_string();
                    return Err(EvalError::NotYetSupported(format!(
                        "calling `{name}` of another crate in a constant"
                    )));
                };
                // The callee's arguments are copies in its own locals.
                let mut arg_places = Vec::with_capacity(values.len());
                for value in &values {
                    let place = self.allocate(value.ty())?;
                    self.copy_op(value, &place)?;
                    arg_places.push(place);
                }
                self.push_frame(owner, body, substs, dest, arg_places, target)?;
            }
            CallableId::StructCtor(_) | CallableId::VariantCtor(_) => {
                self.construct(callable, &values, &dest)?;
                match target {
                    Some(target) => self.go_to(target),
                    None => return Err(EvalError::Unreachable),
                }
            }
        }
        Ok(())
    }

    /// Writes the value constructor `callable` makes of `values` to `dest`.
    fn construct(&mut self, callable: CallableId, values: &[Op], dest: &Place) -> EvalResult<()> {
        let variant = match callable {
            CallableId::VariantCtor(variant) => Some(variant),
            _ => None,
        };
        let base = match variant {
            Some(variant) => self.downcast(dest, variant),
            None => dest.clone(),
        };
        for (index, value) in values.iter().enumerate() {
            let field = self.field(&base, index, value.ty())?;
            self.copy_op(value, &field)?;
        }
        if let Some(variant) = variant {
            let index = self.variant_index(variant);
            self.write_discriminant(index, dest)?;
        }
        Ok(())
    }
}

fn binop_symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Add | BinOp::AddWithOverflow => "+",
        BinOp::Sub | BinOp::SubWithOverflow => "-",
        BinOp::Mul | BinOp::MulWithOverflow => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::BitXor => "^",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::Eq => "==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Ne => "!=",
        BinOp::Ge => ">=",
        BinOp::Gt => ">",
    }
}
