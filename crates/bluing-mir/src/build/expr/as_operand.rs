//! Expressions as operands: a constant, or a temporary moved from.

use crate::build::expr::Category;
use crate::build::{BlockAnd, BlockAndExt, Builder, unpack};
use crate::mir::{BasicBlock, Operand, Place};
use crate::scope::Scope;
use crate::thir::{ExprId, ExprKind};

/// Whether an operand is used after other operands are evaluated, so a
/// constant in it may need a temporary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::build) enum NeedsTemporary {
    /// The operand is the last one built: nothing runs before its use.
    No,
    Maybe,
}

impl Builder<'_, '_> {
    /// `expr` as an operand whose temporary lives in the innermost scope.
    pub(in crate::build) fn as_local_operand(
        &mut self,
        block: BasicBlock,
        expr: ExprId,
    ) -> BlockAnd<Operand> {
        let scope = self.local_scope();
        self.as_operand(block, Some(scope), expr, NeedsTemporary::Maybe)
    }

    /// `expr` as an argument of a call.
    pub(in crate::build) fn as_local_call_operand(
        &mut self,
        block: BasicBlock,
        expr: ExprId,
    ) -> BlockAnd<Operand> {
        let scope = self.local_scope();
        self.as_operand(block, Some(scope), expr, NeedsTemporary::Maybe)
    }

    /// `expr` as an operand. A temporary made for it lives in `scope`
    /// (`None`: to the end of the program).
    pub(in crate::build) fn as_operand(
        &mut self,
        mut block: BasicBlock,
        scope: Option<Scope>,
        expr_id: ExprId,
        needs_temporary: NeedsTemporary,
    ) -> BlockAnd<Operand> {
        let expr = &self.thir.exprs[expr_id];
        if let ExprKind::Scope {
            scope: region_scope,
            value,
            lint_level,
        } = expr.kind
        {
            return self.in_scope(region_scope, lint_level, |this| {
                this.as_operand(block, scope, value, needs_temporary)
            });
        }
        let category = Category::of(&expr.kind).expect("not a scope");
        let ty = expr.ty;
        if category == Category::Constant
            && (needs_temporary == NeedsTemporary::No || !self.needs_drop(ty))
        {
            let constant = self.as_constant(expr_id);
            return block.and(Operand::Constant(Box::new(constant)));
        }
        let temp =
            unpack!(block = self.as_temp(block, scope, expr_id, bluing_ty::ty::Mutability::Mut));
        block.and(Operand::Move(Place::local(temp)))
    }

    /// The operand reading `place`: by copy if its type is `Copy`, else by
    /// move.
    pub(in crate::build) fn consume_by_copy_or_move(&mut self, place: Place) -> Operand {
        let ty = self.place_ty(&place);
        if self.is_copy(ty) {
            Operand::Copy(place)
        } else {
            Operand::Move(place)
        }
    }
}
