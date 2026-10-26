//! Blocks and their statements, conditions, and match arms.

use bluing_hir::body::{
    BinaryOp, Expr as HirExpr, ExprId as HirExprId, LogicOp, MatchArm, Stmt as HirStmt,
};

use super::Builder;
use crate::scope::{Scope, ScopeData, ScopeNode};
use crate::thir::{Arm, ArmId, Block, BlockId, ExprId, ExprKind, Stmt};

impl Builder<'_, '_> {
    /// The block of block expression `hir`.
    pub(super) fn mirror_block(&mut self, hir: HirExprId) -> BlockId {
        let body = self.body;
        let HirExpr::Block(block) = &body.exprs[hir] else {
            unreachable!("lowering makes every block position a block expression")
        };
        let mut stmts = Vec::new();
        for (index, stmt) in block.stmts.iter().enumerate() {
            let index = index as u32;
            let node = ScopeNode::Stmt { block: hir, index };
            let stmt = match stmt {
                HirStmt::Expr { expr, .. } => Stmt::Expr {
                    scope: Scope::node(node),
                    expr: self.mirror_expr(*expr),
                },
                HirStmt::Let {
                    pat,
                    init,
                    else_branch,
                    ..
                } => Stmt::Let {
                    remainder_scope: Scope {
                        node: ScopeNode::Block(hir),
                        data: ScopeData::Remainder(index),
                    },
                    init_scope: Scope::node(node),
                    pattern: Box::new(self.pat_top(*pat)),
                    initializer: init.map(|init| self.mirror_expr(init)),
                    else_block: else_branch.map(|els| self.mirror_block(els)),
                    range: self.body.pat_ranges.get(*pat).copied().unwrap_or_default(),
                },
            };
            stmts.push(self.thir.stmts.alloc(stmt));
        }
        let expr = block.tail.map(|tail| self.mirror_expr(tail));
        self.thir.blocks.alloc(Block {
            scope: Scope::node(ScopeNode::Block(hir)),
            stmts,
            expr,
            targeted_by_break: block.target.is_some(),
            is_unsafe: block.is_unsafe,
            range: self.body.expr_ranges[hir],
        })
    }

    /// The condition of an `if` or a match guard. One that is not a let
    /// chain is used in a scope that drops its temporaries before the
    /// branch runs (rustc's `DropTemps`).
    pub(super) fn mirror_cond(&mut self, condition: HirExprId) -> ExprId {
        if self.is_let_chain(condition) {
            return self.mirror_expr(condition);
        }
        let source = self.mirror_expr(condition);
        let node = ScopeNode::DropTemps(condition);
        let mut expr = self.expr_for(
            condition,
            ExprKind::Use { source },
            self.results.expr_tys[condition],
        );
        expr.temp_lifetime = self.scopes.node_temporary_scope(node);
        self.wrap_in_scopes(node, expr)
    }

    fn is_let_chain(&self, expr: HirExprId) -> bool {
        match &self.body.exprs[expr] {
            HirExpr::Let { .. } => true,
            HirExpr::Binary {
                op: BinaryOp::Logic(LogicOp::And),
                lhs,
                rhs,
            } => self.is_let_chain(*lhs) || self.is_let_chain(*rhs),
            _ => false,
        }
    }

    pub(super) fn mirror_arms(&mut self, match_expr: HirExprId, arms: &[MatchArm]) -> Vec<ArmId> {
        arms.iter()
            .enumerate()
            .map(|(index, arm)| {
                let pattern = Box::new(self.pat_top(arm.pat));
                let guard = arm.guard.map(|guard| self.mirror_cond(guard));
                let body = self.mirror_expr(arm.body);
                let range = self.body.expr_ranges[arm.body];
                self.thir.arms.alloc(Arm {
                    pattern,
                    guard,
                    body,
                    scope: Scope::node(ScopeNode::Arm {
                        match_expr,
                        index: index as u32,
                    }),
                    range,
                })
            })
            .collect()
    }
}
