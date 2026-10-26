//! Blocks and their statements, conditions, and match arms.

use bluing_hir::body::{Expr as HirExpr, ExprId as HirExprId, MatchArm, Stmt as HirStmt};

use super::Builder;
use crate::scope::{Scope, ScopeData, ScopeNode};
use crate::thir::{Arm, ArmId, Block, BlockId, LintLevel, Stmt};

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
                &HirStmt::Let {
                    pat,
                    init,
                    else_branch,
                    from_assignment,
                    range,
                    ..
                } => Stmt::Let {
                    remainder_scope: Scope {
                        node: ScopeNode::Block(hir),
                        data: ScopeData::Remainder(index),
                    },
                    init_scope: Scope::node(node),
                    pattern: Box::new(self.pat_top(pat)),
                    initializer: init.map(|init| self.mirror_expr(init)),
                    else_block: else_branch.map(|els| self.mirror_block(els)),
                    lint_level: LintLevel::Explicit(self.lint_root(range)),
                    from_assignment,
                    range: self.body.pat_ranges.get(pat).copied().unwrap_or_default(),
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

    pub(super) fn mirror_arms(&mut self, match_expr: HirExprId, arms: &[MatchArm]) -> Vec<ArmId> {
        arms.iter()
            .enumerate()
            .map(|(index, arm)| {
                let pattern = Box::new(self.pat_top(arm.pat));
                let guard = arm.guard.map(|guard| self.mirror_expr(guard));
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
                    lint_level: LintLevel::Explicit(self.lint_root(arm.range)),
                    range,
                })
            })
            .collect()
    }
}
