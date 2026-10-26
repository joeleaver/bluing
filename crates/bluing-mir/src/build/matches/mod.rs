//! `match`, `let` patterns, conditions and guards, as rustc lowers them:
//! conditions branch to an if-then scope's `else`, and patterns become a
//! decision tree (`tree.rs`) whose matched candidates bind their variables
//! (`bind.rs`).

mod bind;
mod buckets;
mod candidate;
mod match_pair;
mod test;
mod tree;
mod util;

use bluing_base::TextRange;
use bluing_hir::body::LogicOp;

use super::{BlockAnd, BlockAndExt, Builder, ForGuard, unpack};
use crate::mir::{BasicBlock, FakeReadCause, Operand, Place, SwitchTargets, TerminatorKind};
use crate::scope::{Scope, ScopeData};
use crate::thir::{ArmId, BindingMode, ExprId, ExprKind, Pat, PatKind, UnaryOp};

/// How a `let` in a condition declares its bindings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DeclareLetBindings {
    /// As usual.
    Yes,
    /// Not here: the caller does (a guard, `let ... else`).
    No,
    /// There is no `let` (the operands of `||`, `!`, `&&` outside
    /// conditions).
    LetNotPermitted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ScheduleDrops {
    Yes,
    No,
}

impl Builder<'_, '_> {
    /// Builds the condition `expr`: continues in the returned block when it
    /// holds, and leaves for the `else` of the innermost if-then scope when
    /// not. The condition's temporaries live in `temp_scope_override` (by
    /// default the innermost scope).
    pub(super) fn then_else_break(
        &mut self,
        block: BasicBlock,
        expr_id: ExprId,
        temp_scope_override: Option<Scope>,
        declare_let_bindings: DeclareLetBindings,
    ) -> BlockAnd<()> {
        let expr = &self.thir.exprs[expr_id];
        let range = expr.range;
        match expr.kind {
            ExprKind::LogicalOp {
                op: LogicOp::And,
                lhs,
                rhs,
            } => {
                let lhs_then = self
                    .then_else_break(block, lhs, temp_scope_override, declare_let_bindings)
                    .into_block();
                self.then_else_break(lhs_then, rhs, temp_scope_override, declare_let_bindings)
            }
            ExprKind::LogicalOp {
                op: LogicOp::Or,
                lhs,
                rhs,
            } => {
                let local_scope = self.local_scope();
                let (lhs_success, failure) = self.in_if_then_scope(local_scope, |this| {
                    this.then_else_break(
                        block,
                        lhs,
                        temp_scope_override,
                        DeclareLetBindings::LetNotPermitted,
                    )
                });
                let rhs_success = self
                    .then_else_break(
                        failure,
                        rhs,
                        temp_scope_override,
                        DeclareLetBindings::LetNotPermitted,
                    )
                    .into_block();
                // The two ways to success meet in a new block (the right's
                // may hold statements the left's must not run).
                let success = self.cfg.start_new_block();
                self.cfg.goto(lhs_success, range, success);
                self.cfg.goto(rhs_success, range, success);
                success.unit()
            }
            ExprKind::Unary {
                op: UnaryOp::Not,
                arg,
            } => {
                let local_scope = self.local_scope();
                let (success, failure) = self.in_if_then_scope(local_scope, |this| {
                    this.then_else_break(
                        block,
                        arg,
                        temp_scope_override,
                        DeclareLetBindings::LetNotPermitted,
                    )
                });
                self.break_for_else(success, range);
                failure.unit()
            }
            ExprKind::Scope { scope, value } => self.in_scope(scope, |this| {
                this.then_else_break(block, value, temp_scope_override, declare_let_bindings)
            }),
            ExprKind::Use { source } => {
                self.then_else_break(block, source, temp_scope_override, declare_let_bindings)
            }
            ExprKind::Let { expr, ref pat } => {
                self.lower_let_expr(block, expr, pat, declare_let_bindings)
            }
            _ => {
                let mut block = block;
                let temp_scope = temp_scope_override.unwrap_or_else(|| self.local_scope());
                let temp = unpack!(
                    block = self.as_temp(
                        block,
                        Some(temp_scope),
                        expr_id,
                        bluing_ty::ty::Mutability::Mut
                    )
                );
                let then_block = self.cfg.start_new_block();
                let else_block = self.cfg.start_new_block();
                self.cfg.terminate(
                    block,
                    range,
                    TerminatorKind::SwitchInt {
                        discr: Operand::Move(Place::local(temp)),
                        targets: SwitchTargets::if_(then_block, else_block),
                    },
                );
                self.break_for_else(else_block, range);
                then_block.unit()
            }
        }
    }

    /// `match scrutinee { arms }` into `destination`.
    pub(super) fn match_expr(
        &mut self,
        destination: Place,
        mut block: BasicBlock,
        scrutinee: ExprId,
        arms: &[ArmId],
        range: TextRange,
    ) -> BlockAnd<()> {
        let scrutinee_range = self.thir.exprs[scrutinee].range;
        let scrutinee_place = unpack!(block = self.lower_scrutinee(block, scrutinee));
        let match_start = TextRange::new(range.start(), scrutinee_range.end());
        let thir = self.thir;
        let patterns = arms
            .iter()
            .map(|&arm| {
                let arm = &thir.arms[arm];
                (&*arm.pattern, arm.guard.is_some())
            })
            .collect();
        let built = self.lower_match_tree(
            block,
            scrutinee_range,
            &scrutinee_place,
            match_start,
            patterns,
            false,
        );
        let fake_borrow_temps = built.fake_borrow_temps;
        let mut arm_end_blocks = Vec::new();
        for (&arm_id, branch) in arms.iter().zip(built.branches) {
            let arm = &thir.arms[arm_id];
            let match_scope = self.local_scope();
            let guard_scope = arm.guard.map(|_| Scope {
                data: ScopeData::MatchGuard,
                ..arm.scope
            });
            let end = self
                .in_scope(arm.scope, |this| {
                    this.opt_in_scope(guard_scope, |this| {
                        // The temporaries of an `if let` guard are made once
                        // for the alternatives of an or-pattern.
                        let old_fixed_temps_scope =
                            std::mem::replace(&mut this.fixed_temps_scope, guard_scope);
                        this.declare_bindings(&arm.pattern, arm.guard);
                        let arm_block = this.bind_pattern(
                            range,
                            branch,
                            &fake_borrow_temps,
                            scrutinee_range,
                            Some((arm_id, match_scope)),
                        );
                        this.fixed_temps_scope = old_fixed_temps_scope;
                        this.expr_into_dest(destination.clone(), arm_block, arm.body)
                    })
                })
                .into_block();
            arm_end_blocks.push(end);
        }
        // The arms meet here.
        let end_block = self.cfg.start_new_block();
        let end_brace = TextRange::new(range.end(), range.end());
        for arm_block in arm_end_blocks {
            let last = self.cfg.block_data(arm_block).statements.last();
            let range = last.map_or(end_brace, |statement| statement.range);
            self.cfg.goto(arm_block, range, end_block);
        }
        end_block.unit()
    }

    /// The place a scrutinee is, mentioned so borrow checking checks it is
    /// valid even when no pattern reads it.
    fn lower_scrutinee(&mut self, mut block: BasicBlock, scrutinee: ExprId) -> BlockAnd<Place> {
        let place = unpack!(block = self.as_place(block, scrutinee));
        let range = self.thir.exprs[scrutinee].range;
        self.cfg.push_place_mention(block, range, place.clone());
        block.and(place)
    }

    /// `let pattern = initializer;` with an irrefutable pattern.
    pub(super) fn expr_into_pattern(
        &mut self,
        mut block: BasicBlock,
        pattern: &Pat,
        initializer: ExprId,
    ) -> BlockAnd<()> {
        match &pattern.kind {
            // `let x = ..` writes into `x` directly.
            &PatKind::Binding {
                local,
                mode: BindingMode::Move,
                subpattern: None,
                ..
            } => {
                let place = self.storage_live_binding(
                    block,
                    local,
                    pattern.range,
                    ForGuard::OutsideGuard,
                    ScheduleDrops::Yes,
                );
                block = self
                    .expr_into_dest(place.clone(), block, initializer)
                    .into_block();
                // A read, so a borrow the variable holds lives at least
                // until here.
                self.cfg
                    .push_fake_read(block, pattern.range, FakeReadCause::ForLet, place);
                self.schedule_drop_for_binding(local, ForGuard::OutsideGuard);
                block.unit()
            }
            _ => {
                let place = unpack!(block = self.lower_scrutinee(block, initializer));
                self.place_into_pattern(block, pattern, place)
            }
        }
    }

    /// Matches the irrefutable `pattern` against `place` and binds it.
    pub(super) fn place_into_pattern(
        &mut self,
        block: BasicBlock,
        pattern: &Pat,
        place: Place,
    ) -> BlockAnd<()> {
        let built = self.lower_match_tree(
            block,
            pattern.range,
            &place,
            pattern.range,
            vec![(pattern, false)],
            false,
        );
        let branch = built
            .branches
            .into_iter()
            .next()
            .expect("one pattern, one branch");
        self.bind_pattern(pattern.range, branch, &[], pattern.range, None)
            .unit()
    }

    /// `let pat = expr` in a condition: continues in the returned block
    /// when it matches (bound), and leaves for the `else` when not.
    pub(super) fn lower_let_expr(
        &mut self,
        mut block: BasicBlock,
        expr: ExprId,
        pat: &Pat,
        declare_let_bindings: DeclareLetBindings,
    ) -> BlockAnd<()> {
        let expr_range = self.thir.exprs[expr].range;
        let scrutinee = unpack!(block = self.lower_scrutinee(block, expr));
        let built = self.lower_match_tree(
            block,
            expr_range,
            &scrutinee,
            pat.range,
            vec![(pat, false)],
            true,
        );
        let branch = built
            .branches
            .into_iter()
            .next()
            .expect("one pattern, one branch");
        self.break_for_else(built.otherwise_block, expr_range);
        match declare_let_bindings {
            DeclareLetBindings::Yes => self.declare_bindings(pat, None),
            DeclareLetBindings::No => {}
            DeclareLetBindings::LetNotPermitted => {
                unreachable!("no `let` expression here")
            }
        }
        let success = self.bind_pattern(pat.range, branch, &[], expr_range, None);
        success.unit()
    }
}
