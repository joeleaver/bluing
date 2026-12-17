//! Expressions whose value is not used: statements, assignments and
//! jumps.

use bluing_ty::ty::Mutability;

use super::as_rvalue::arith_op;
use crate::build::scope::BreakableTarget;
use crate::build::{BlockAnd, BlockAndExt, Builder, unpack};
use crate::mir::{BasicBlock, Operand};
use crate::scope::Scope;
use crate::thir::{ExprId, ExprKind};

impl Builder<'_, '_> {
    /// Builds `expr` for its effects. A value that needs a place goes in a
    /// temporary dropped at the end of `statement_scope`, which only
    /// expressions without a destination of their own may leave out.
    pub(in crate::build) fn stmt_expr(
        &mut self,
        mut block: BasicBlock,
        expr_id: ExprId,
        statement_scope: Option<Scope>,
    ) -> BlockAnd<()> {
        let expr = &self.thir.exprs[expr_id];
        let range = expr.range;
        match expr.kind {
            ExprKind::Scope {
                scope,
                value,
                lint_level,
            } => self.in_scope(scope, lint_level, |this| {
                this.stmt_expr(block, value, statement_scope)
            }),
            ExprKind::Assign { lhs, rhs } => {
                // Right to left, which suits borrow checking of `x[j] = x[i]`
                // with overloaded indexing.
                let lhs_ty = self.thir.exprs[lhs].ty;
                let lhs_range = self.thir.exprs[lhs].range;
                let rhs = unpack!(block = self.as_local_rvalue(block, rhs));
                let lhs = unpack!(block = self.as_place(block, lhs));
                if self.needs_drop(lhs_ty) {
                    block = self
                        .build_drop_and_replace(block, lhs_range, lhs, rhs)
                        .into_block();
                } else {
                    self.cfg
                        .push_assign(block, self.source_info(range), lhs, rhs);
                }
                block.unit()
            }
            ExprKind::AssignOp { op, lhs, rhs } => {
                // Right to left too. Only `Copy` operands get here (the
                // others call their trait's method), so there is nothing to
                // drop.
                let lhs_ty = self.thir.exprs[lhs].ty;
                let rhs = unpack!(block = self.as_local_operand(block, rhs));
                let lhs = unpack!(block = self.as_place(block, lhs));
                let result = unpack!(
                    block = self.build_binary_op(
                        block,
                        arith_op(op),
                        range,
                        lhs_ty,
                        Operand::Copy(lhs.clone()),
                        rhs
                    )
                );
                self.cfg
                    .push_assign(block, self.source_info(range), lhs, result);
                block.unit()
            }
            ExprKind::Continue { label } => {
                self.break_scope(block, None, BreakableTarget::Continue(label), range)
            }
            ExprKind::Break { label, value } => {
                self.break_scope(block, value, BreakableTarget::Break(label), range)
            }
            ExprKind::Return { value } => {
                self.break_scope(block, value, BreakableTarget::Return, range)
            }
            _ => {
                assert!(
                    statement_scope.is_some(),
                    "an expression used for its effects has a statement scope"
                );
                let temp = self.as_temp(block, statement_scope, expr_id, Mutability::Not);
                let BlockAnd(block, _) = temp;
                block.unit()
            }
        }
    }
}
