//! What statements and rvalues do. rustc evaluates constants on MIR whose
//! fake reads, fake borrows and place mentions were removed after borrow
//! checking, so here they do nothing.

use bluing_ty::ty::Mutability;

use super::error::EvalResult;
use super::frame::Interp;
use super::place::Place;
use super::value::{Immediate, Scalar};
use crate::mir::{AggregateKind, BorrowKind, Operand, Rvalue, StatementKind};

impl Interp<'_, '_, '_> {
    pub fn statement(&mut self, kind: &StatementKind) -> EvalResult<()> {
        match kind {
            StatementKind::Assign(place, rvalue) => {
                if let Rvalue::Ref(BorrowKind::Fake(_), _) = rvalue {
                    return Ok(());
                }
                let dest = self.eval_place(place)?;
                self.rvalue(rvalue, &dest)
            }
            StatementKind::FakeRead(..) | StatementKind::PlaceMention(_) => Ok(()),
            &StatementKind::StorageLive(local) => self.storage_live(local),
            &StatementKind::StorageDead(local) => {
                self.storage_dead(local);
                Ok(())
            }
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue, dest: &Place) -> EvalResult<()> {
        match rvalue {
            Rvalue::Use(operand) => {
                let op = self.eval_operand(operand)?;
                self.copy_op(&op, dest)
            }
            Rvalue::Repeat(operand, count) => {
                let count = self.monomorphize_const(*count)? as u64;
                let op = self.eval_operand(operand)?;
                for index in 0..count {
                    let element = self.index(dest, index)?;
                    self.copy_op(&op, &element)?;
                }
                Ok(())
            }
            Rvalue::Ref(kind, place) => {
                let src = self.eval_place(place)?;
                let mutability = match kind {
                    BorrowKind::Shared | BorrowKind::Fake(_) => Mutability::Not,
                    BorrowKind::Mut { .. } => Mutability::Mut,
                };
                let mut ptr = src.ptr;
                // A shared reference to a type without interior mutability
                // (no type has any yet) cannot write.
                if mutability == Mutability::Not
                    && let Some(provenance) = &mut ptr.provenance
                {
                    *provenance = provenance.as_immutable();
                }
                self.write_pointer_value(ptr, src.meta, dest)
            }
            Rvalue::RawPtr(_, place) => {
                let src = self.eval_place(place)?;
                self.write_pointer_value(src.ptr, src.meta, dest)
            }
            Rvalue::Cast(kind, operand, ty) => {
                let op = self.eval_operand(operand)?;
                let ty = self.monomorphize(*ty);
                self.cast(&op, *kind, ty, dest)
            }
            Rvalue::BinaryOp(op, operands) => {
                let (left, right) = &**operands;
                let left = self.eval_operand(left)?;
                let right = self.eval_operand(right)?;
                let result = self.binary_op(*op, &left, &right)?;
                self.write_immediate(result, dest)
            }
            Rvalue::UnaryOp(op, operand) => {
                let operand = self.eval_operand(operand)?;
                let result = self.unary_op(*op, &operand)?;
                self.write_immediate(result, dest)
            }
            Rvalue::Discriminant(place) => {
                let place = self.eval_place(place)?;
                let variant = self.read_discriminant(&place)?;
                let discriminant = self.discriminant_of(&place, variant);
                let size = dest.layout.size;
                self.write_scalar(Scalar::from_int(discriminant, size), dest)
            }
            Rvalue::Aggregate(kind, operands) => self.aggregate(kind, operands, dest),
        }
    }

    /// Writes a pointer (with the length of an unsized pointee) to `dest`.
    fn write_pointer_value(
        &mut self,
        ptr: super::value::Pointer,
        meta: Option<u64>,
        dest: &Place,
    ) -> EvalResult<()> {
        let pointer = Scalar::from_pointer(ptr);
        let imm = match meta {
            Some(len) => Immediate::ScalarPair(pointer, Scalar::from_uint(u128::from(len), 4)),
            None => Immediate::Scalar(pointer),
        };
        self.write_immediate(imm, dest)
    }

    fn aggregate(
        &mut self,
        kind: &AggregateKind,
        operands: &[Operand],
        dest: &Place,
    ) -> EvalResult<()> {
        // As rustc, the discriminant of what is not an enum is written
        // too: a check that the value can exist.
        let (variant, base) = match kind {
            AggregateKind::Adt {
                variant: Some(variant),
                ..
            } => (self.variant_index(*variant), self.downcast(dest, *variant)),
            _ => (0, dest.clone()),
        };
        for (index, operand) in operands.iter().enumerate() {
            let op = self.eval_operand(operand)?;
            let field = match kind {
                AggregateKind::Array(_) => self.index(dest, index as u64)?,
                _ => self.field(&base, index, op.ty())?,
            };
            self.copy_op(&op, &field)?;
        }
        self.write_discriminant(variant, dest)?;
        Ok(())
    }
}

/// Calls `f` with each operand of `rvalue`.
pub fn rvalue_operands(rvalue: &Rvalue, f: &mut impl FnMut(&Operand)) {
    match rvalue {
        Rvalue::Use(operand)
        | Rvalue::Repeat(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand) => f(operand),
        Rvalue::BinaryOp(_, operands) => {
            f(&operands.0);
            f(&operands.1);
        }
        Rvalue::Aggregate(_, operands) => operands.iter().for_each(f),
        Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Discriminant(_) => {}
    }
}
