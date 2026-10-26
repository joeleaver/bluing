//! Bindings: declaring the variables of patterns, and binding them once a
//! candidate matched, around its arm's guard.

use bluing_base::TextRange;
use bluing_hir::body::LocalId;
use bluing_ty::ty::{Mutability, Region, Ty, TyKind};

use super::ScheduleDrops;
use super::candidate::{Binding, MatchTreeBranch, MatchTreeSubBranch};
use super::util::ref_pat_borrow_kind;
use crate::build::scope::DropKind;
use crate::build::{Builder, ForGuard, GuardFrame, LocalsForNode};
use crate::mir::{
    BasicBlock, BorrowKind, FakeBorrowKind, FakeReadCause, Local, LocalDecl, LocalInfo, Place,
    Rvalue, StatementKind, VarDebugInfo,
};
use crate::scope::Scope;
use crate::thir::{ArmId, BindingMode, ExprId, ExprKind, Pat, PatKind};

/// A variable a pattern binds, where it first binds it.
#[derive(Clone, Copy)]
pub(in crate::build) struct PrimaryBinding {
    pub(in crate::build) var: LocalId,
    pub(in crate::build) range: TextRange,
    pub(in crate::build) var_ty: Ty,
    pub(in crate::build) mode: BindingMode,
    /// Whether the binding is `mut`.
    pub(in crate::build) mutable: bool,
}

impl Builder<'_, '_> {
    /// Binds the candidate of `branch` that matched (each alternative of an
    /// or-pattern its own way), with the arm's guard if it has one;
    /// returns where the arm's body starts.
    pub(super) fn bind_pattern(
        &mut self,
        outer_range: TextRange,
        branch: MatchTreeBranch,
        fake_borrow_temps: &[(Place, Local, FakeBorrowKind)],
        scrutinee_range: TextRange,
        arm_match_scope: Option<(ArmId, Scope)>,
    ) -> BasicBlock {
        if branch.sub_branches.len() == 1 {
            let sub_branch = branch
                .sub_branches
                .into_iter()
                .next()
                .expect("one sub-branch");
            return self.bind_and_guard_matched_candidate(
                sub_branch,
                fake_borrow_temps,
                scrutinee_range,
                arm_match_scope,
                ScheduleDrops::Yes,
            );
        }
        // The drops are scheduled once, for the last alternative built:
        // `Ok(x) | Err(x) if return => ..` must not drop `x` on `return`,
        // as it is not bound yet. Building the alternatives last first
        // gives the first one's drop order.
        let target = self.cfg.start_new_block();
        let count = branch.sub_branches.len();
        for (index, sub_branch) in branch.sub_branches.into_iter().rev().enumerate() {
            let schedule_drops = if index + 1 == count {
                ScheduleDrops::Yes
            } else {
                ScheduleDrops::No
            };
            let end = self.bind_and_guard_matched_candidate(
                sub_branch,
                fake_borrow_temps,
                scrutinee_range,
                arm_match_scope,
                schedule_drops,
            );
            self.cfg.goto(end, outer_range, target);
        }
        target
    }

    fn bind_and_guard_matched_candidate(
        &mut self,
        sub_branch: MatchTreeSubBranch,
        fake_borrows: &[(Place, Local, FakeBorrowKind)],
        scrutinee_range: TextRange,
        arm_match_scope: Option<(ArmId, Scope)>,
        schedule_drops: ScheduleDrops,
    ) -> BasicBlock {
        let block = sub_branch.success_block;
        let guard = arm_match_scope.and_then(|(arm, match_scope)| {
            let arm = &self.thir.arms[arm];
            arm.guard.map(|guard| (guard, arm.scope, match_scope))
        });
        let Some((guard, arm_scope, match_scope)) = guard else {
            // Nothing to wait for: bind for the body now.
            self.bind_matched_candidate_for_arm_body(block, schedule_drops, &sub_branch.bindings);
            return block;
        };
        // In the guard, bindings are read through references to the
        // matched places.
        self.bind_matched_candidate_for_guard(block, &sub_branch.bindings);
        self.guard_context.push(GuardFrame {
            locals: sub_branch.bindings.iter().map(|b| b.var).collect(),
        });
        for (place, temp, kind) in fake_borrows {
            let borrow = Rvalue::Ref(BorrowKind::Fake(*kind), place.clone());
            self.cfg
                .push_assign(block, scrutinee_range, Place::local(*temp), borrow);
        }
        let (post_guard, otherwise_post_guard) = self.in_if_then_scope(match_scope, |this| {
            this.then_else_break(block, guard, None, super::DeclareLetBindings::No)
        });
        // Only the drops of the last alternative built stay scheduled.
        if schedule_drops == ScheduleDrops::No {
            self.clear_match_arm_and_guard_scopes(arm_scope);
        }
        let guard_range = self.thir.exprs[guard].range;
        let guard_end = TextRange::new(guard_range.end(), guard_range.end());
        self.guard_context.pop();
        for (_, temp, _) in fake_borrows {
            self.cfg.push_fake_read(
                post_guard,
                guard_end,
                FakeReadCause::ForMatchGuard,
                Place::local(*temp),
            );
        }
        self.cfg.goto(
            otherwise_post_guard,
            guard_range,
            sub_branch.otherwise_block,
        );
        // Bind after the guard passed, for this candidate only (binding in
        // the arm would bind every alternative's in one place).
        let by_value: Vec<Binding> = sub_branch
            .bindings
            .iter()
            .filter(|binding| binding.mode == BindingMode::Move)
            .cloned()
            .collect();
        // The places by-value bindings read may not have changed in the
        // guard.
        for binding in &by_value {
            let reference = self.var_local_id(binding.var, ForGuard::RefWithinGuard);
            self.cfg.push_fake_read(
                post_guard,
                guard_end,
                FakeReadCause::ForGuardBinding,
                Place::local(reference),
            );
        }
        self.bind_matched_candidate_for_arm_body(post_guard, schedule_drops, &by_value);
        post_guard
    }

    /// Binds each binding's reference for the guard: to the matched place
    /// for a by-value binding, to the binding (bound now) for a by-reference
    /// one.
    fn bind_matched_candidate_for_guard(&mut self, block: BasicBlock, bindings: &[Binding]) {
        for binding in bindings {
            let ref_for_guard = self.storage_live_binding(
                block,
                binding.var,
                binding.range,
                ForGuard::RefWithinGuard,
                ScheduleDrops::Yes,
            );
            match binding.mode {
                BindingMode::Move => {
                    let rvalue = Rvalue::Ref(BorrowKind::Shared, binding.source.clone());
                    self.cfg
                        .push_assign(block, binding.range, ref_for_guard, rvalue);
                }
                BindingMode::Ref(mutability) => {
                    let value_for_arm = self.storage_live_binding(
                        block,
                        binding.var,
                        binding.range,
                        ForGuard::OutsideGuard,
                        ScheduleDrops::Yes,
                    );
                    let rvalue =
                        Rvalue::Ref(ref_pat_borrow_kind(mutability), binding.source.clone());
                    self.cfg
                        .push_assign(block, binding.range, value_for_arm.clone(), rvalue);
                    let rvalue = Rvalue::Ref(BorrowKind::Shared, value_for_arm);
                    self.cfg
                        .push_assign(block, binding.range, ref_for_guard, rvalue);
                }
            }
        }
    }

    fn bind_matched_candidate_for_arm_body(
        &mut self,
        block: BasicBlock,
        schedule_drops: ScheduleDrops,
        bindings: &[Binding],
    ) {
        for binding in bindings {
            let local = self.storage_live_binding(
                block,
                binding.var,
                binding.range,
                ForGuard::OutsideGuard,
                schedule_drops,
            );
            if schedule_drops == ScheduleDrops::Yes {
                self.schedule_drop_for_binding(binding.var, ForGuard::OutsideGuard);
            }
            let rvalue = match binding.mode {
                BindingMode::Move => {
                    Rvalue::Use(self.consume_by_copy_or_move(binding.source.clone()))
                }
                BindingMode::Ref(mutability) => {
                    Rvalue::Ref(ref_pat_borrow_kind(mutability), binding.source.clone())
                }
            };
            self.cfg.push_assign(block, binding.range, local, rvalue);
        }
    }

    /// Declares the variables `pattern` binds (and those of a guard's `let`
    /// patterns), each with a reference for the guard if there is one.
    pub(in crate::build) fn declare_bindings(&mut self, pattern: &Pat, guard: Option<ExprId>) {
        self.visit_primary_bindings(pattern, &mut |this, binding| {
            this.declare_binding(binding, guard.is_some());
        });
        if let Some(guard) = guard {
            self.declare_guard_bindings(guard);
        }
    }

    fn declare_guard_bindings(&mut self, guard: ExprId) {
        match &self.thir.exprs[guard].kind {
            ExprKind::Let { pat, .. } => self.declare_bindings(pat, None),
            &ExprKind::Scope { value, .. } => self.declare_guard_bindings(value),
            &ExprKind::Use { source } => self.declare_guard_bindings(source),
            &ExprKind::LogicalOp {
                op: bluing_hir::body::LogicOp::And,
                lhs,
                rhs,
            } => {
                self.declare_guard_bindings(lhs);
                self.declare_guard_bindings(rhs);
            }
            _ => {}
        }
    }

    fn declare_binding(&mut self, binding: PrimaryBinding, has_guard: bool) {
        let PrimaryBinding {
            var,
            range,
            var_ty,
            mode,
            mutable,
        } = binding;
        let name = self.hir.locals[var].name.clone();
        let for_arm_body = self.push_local(LocalDecl {
            mutability: if mutable {
                Mutability::Mut
            } else {
                Mutability::Not
            },
            ty: var_ty,
            range,
            info: LocalInfo::User { var, mode },
        });
        self.var_debug_info.push(VarDebugInfo {
            name: name.clone(),
            local: for_arm_body,
        });
        let locals = if has_guard {
            let ty = self
                .cx
                .interner
                .intern(TyKind::Ref(Region::Erased, var_ty, Mutability::Not));
            let ref_for_guard = self.push_local(LocalDecl {
                mutability: Mutability::Not,
                ty,
                range,
                info: LocalInfo::RefForGuard(for_arm_body),
            });
            self.var_debug_info.push(VarDebugInfo {
                name,
                local: ref_for_guard,
            });
            LocalsForNode::ForGuard {
                ref_for_guard,
                for_arm_body,
            }
        } else {
            LocalsForNode::One(for_arm_body)
        };
        self.var_indices.insert(var, locals);
    }

    /// Calls `f` for each variable `pattern` binds, at its first binding.
    pub(in crate::build) fn visit_primary_bindings(
        &mut self,
        pattern: &Pat,
        f: &mut impl FnMut(&mut Self, PrimaryBinding),
    ) {
        match &pattern.kind {
            PatKind::Binding {
                local,
                var_ty,
                mode,
                mutable,
                subpattern,
                is_primary,
            } => {
                if *is_primary {
                    let binding = PrimaryBinding {
                        var: *local,
                        range: pattern.range,
                        var_ty: *var_ty,
                        mode: *mode,
                        mutable: *mutable,
                    };
                    f(self, binding);
                }
                if let Some(subpattern) = subpattern {
                    self.visit_primary_bindings(subpattern, f);
                }
            }
            PatKind::Array {
                prefix,
                slice,
                suffix,
            }
            | PatKind::Slice {
                prefix,
                slice,
                suffix,
            } => {
                for pat in prefix.iter().chain(slice.as_deref()).chain(suffix) {
                    self.visit_primary_bindings(pat, f);
                }
            }
            PatKind::Wild | PatKind::Constant { .. } | PatKind::Range { .. } => {}
            PatKind::Deref { subpattern } => self.visit_primary_bindings(subpattern, f),
            PatKind::Leaf { subpatterns } | PatKind::Variant { subpatterns, .. } => {
                for field in subpatterns {
                    self.visit_primary_bindings(&field.pattern, f);
                }
            }
            PatKind::Or { pats } => {
                for pat in pats {
                    self.visit_primary_bindings(pat, f);
                }
            }
        }
    }

    /// Starts the storage of a binding's local (or its reference for the
    /// guard), ending it with the variable's scope.
    pub(in crate::build) fn storage_live_binding(
        &mut self,
        block: BasicBlock,
        var: LocalId,
        range: TextRange,
        for_guard: ForGuard,
        schedule_drop: ScheduleDrops,
    ) -> Place {
        let local = self.var_local_id(var, for_guard);
        self.cfg
            .push(block, range, StatementKind::StorageLive(local));
        if let Some(scope) = self.region_scope_tree.var_scope(var)
            && schedule_drop == ScheduleDrops::Yes
        {
            self.schedule_drop(scope, local, DropKind::Storage);
        }
        Place::local(local)
    }

    pub(in crate::build) fn schedule_drop_for_binding(
        &mut self,
        var: LocalId,
        for_guard: ForGuard,
    ) {
        let local = self.var_local_id(var, for_guard);
        if let Some(scope) = self.region_scope_tree.var_scope(var) {
            self.schedule_drop(scope, local, DropKind::Value);
        }
    }
}
