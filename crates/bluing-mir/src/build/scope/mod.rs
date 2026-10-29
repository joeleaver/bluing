//! The scope stack, as rustc's MIR building keeps it. Each region scope
//! entered while building is a frame collecting the drops (of values, and
//! of locals' storage) due when control leaves it. Leaving by falling
//! through builds the drops in place; leaving by `break`, `continue`,
//! `return` or the `else` of a condition records them in a drop tree of
//! the scope left, built once it is done; unwinding records them in the
//! unwind tree, built at the end.

mod drop_tree;
mod exit;
mod source;
mod unwind;

use bluing_base::TextRange;

use super::{BlockAnd, BlockAndExt, Builder};
use crate::mir::{
    BasicBlock, Local, Operand, Place, SourceInfo, SourceScope, TerminatorKind, UnwindAction,
};
use crate::scope::{Scope, ScopeData, ScopeNode};
use crate::thir::LintLevel;
use drop_tree::{DropIdx, DropTree};

#[derive(Default)]
pub(super) struct Scopes {
    scopes: Vec<ScopeFrame>,
    /// The loops and labeled blocks `break` and `continue` may leave, and
    /// the function body `return` leaves.
    breakable_scopes: Vec<BreakableScope>,
    /// The innermost `if` (or match guard) whose condition is being built.
    if_then_scope: Option<IfThenScope>,
    unwind_drops: Option<DropTree>,
}

struct ScopeFrame {
    region_scope: Scope,
    /// The source scope it was entered in, where its drops are.
    source_scope: SourceScope,
    /// What to drop when leaving the scope, in the order scheduled; they
    /// are dropped last first.
    drops: Vec<DropData>,
    /// Operands moved into a call, whose drops the normal way out skips.
    moved_locals: Vec<Local>,
    /// The unwind tree node dropping what this scope and those outside it
    /// hold.
    cached_unwind_block: Option<DropIdx>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct DropData {
    pub(super) source_info: SourceInfo,
    pub(super) local: Local,
    pub(super) kind: DropKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DropKind {
    /// Run the value's destructor.
    Value,
    /// End the local's storage.
    Storage,
}

struct BreakableScope {
    region_scope: Scope,
    /// Where the value of a `break` (or `return`) goes.
    break_destination: Place,
    break_drops: DropTree,
    /// For a loop, the drops of `continue`.
    continue_drops: Option<DropTree>,
}

struct IfThenScope {
    region_scope: Scope,
    /// The drops on the ways to the `else` branch.
    else_drops: DropTree,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum BreakableTarget {
    Continue(Scope),
    Break(Scope),
    Return,
}

impl Scopes {
    fn scope_index(&self, region_scope: Scope) -> usize {
        self.scopes
            .iter()
            .rposition(|scope| scope.region_scope == region_scope)
            .unwrap_or_else(|| panic!("{region_scope:?} is on the scope stack"))
    }

    fn topmost(&self) -> Scope {
        self.scopes
            .last()
            .expect("a scope is on the stack")
            .region_scope
    }

    fn unwind_drops(&mut self) -> &mut DropTree {
        self.unwind_drops.get_or_insert_with(DropTree::new)
    }
}

impl Builder<'_, '_> {
    /// Builds `f` inside `region_scope`, then the drops due when it ends;
    /// in a new source scope if `lint_level` changes the lint levels.
    pub(super) fn in_scope<R>(
        &mut self,
        region_scope: Scope,
        lint_level: LintLevel,
        f: impl FnOnce(&mut Self) -> BlockAnd<R>,
    ) -> BlockAnd<R> {
        let source_scope = self.source_scope;
        if let LintLevel::Explicit(current) = lint_level {
            let parent = self.current_lint_root();
            let range = self.scope_range(region_scope);
            self.maybe_new_source_scope(range, current, parent);
        }
        self.push_scope(region_scope);
        let BlockAnd(block, value) = f(self);
        let block = self.pop_scope(region_scope, block).into_block();
        self.source_scope = source_scope;
        BlockAnd(block, value)
    }

    /// [`Self::in_scope`] if there is a scope.
    pub(super) fn opt_in_scope<R>(
        &mut self,
        region_scope: Option<Scope>,
        f: impl FnOnce(&mut Self) -> BlockAnd<R>,
    ) -> BlockAnd<R> {
        match region_scope {
            Some(region_scope) => self.in_scope(region_scope, LintLevel::Inherited, f),
            None => f(self),
        }
    }

    pub(super) fn push_scope(&mut self, region_scope: Scope) {
        self.scopes.scopes.push(ScopeFrame {
            region_scope,
            source_scope: self.source_scope,
            drops: Vec::new(),
            moved_locals: Vec::new(),
            cached_unwind_block: None,
        });
    }

    /// Leaves the innermost scope, `region_scope`, building its drops after
    /// `block`.
    pub(super) fn pop_scope(&mut self, region_scope: Scope, block: BasicBlock) -> BlockAnd<()> {
        let block = self.leave_top_scope(block);
        let scope = self.scopes.scopes.pop().expect("a scope is on the stack");
        assert_eq!(scope.region_scope, region_scope);
        block.unit()
    }

    /// Builds the drops of the innermost scope after `block`, returning
    /// the block after them.
    fn leave_top_scope(&mut self, block: BasicBlock) -> BasicBlock {
        let needs_cleanup = self
            .scopes
            .scopes
            .last()
            .is_some_and(|scope| scope.drops.iter().any(|d| d.kind == DropKind::Value));
        let mut unwind_to = if needs_cleanup {
            self.diverge_cleanup()
        } else {
            DropIdx(u32::MAX)
        };
        let scope = self.scopes.scopes.last().expect("a scope is on the stack");
        let unwind_drops = self.scopes.unwind_drops.get_or_insert_with(DropTree::new);
        let mut block = block;
        for drop in scope.drops.iter().rev() {
            match drop.kind {
                DropKind::Value => {
                    // If this drop panics, unwinding continues with the
                    // drops after it.
                    let node = &unwind_drops.drop_nodes[unwind_to.0 as usize];
                    debug_assert_eq!(node.data.local, drop.local);
                    unwind_to = node.next;
                    // A value moved into a call is not dropped on the way
                    // out (but still on the unwind path).
                    if scope.moved_locals.contains(&drop.local) {
                        continue;
                    }
                    unwind_drops.add_entry_point(block, unwind_to);
                    let next = self.cfg.start_new_block();
                    self.cfg.terminate(
                        block,
                        drop.source_info,
                        TerminatorKind::Drop {
                            place: Place::local(drop.local),
                            target: next,
                            unwind: UnwindAction::Continue,
                            replace: false,
                        },
                    );
                    block = next;
                }
                DropKind::Storage => {
                    assert!(
                        drop.local.index() > self.arg_count,
                        "arguments' storage never ends"
                    );
                    self.cfg.push(
                        block,
                        drop.source_info,
                        crate::mir::StatementKind::StorageDead(drop.local),
                    );
                }
            }
        }
        block
    }

    /// The scope temporaries of an operand live in: the innermost one.
    pub(super) fn local_scope(&self) -> Scope {
        self.scopes.topmost()
    }

    /// Drops `local` (its value, or its storage) when `region_scope` ends.
    /// Values whose type needs no drop are left alone.
    pub(super) fn schedule_drop(&mut self, region_scope: Scope, local: Local, kind: DropKind) {
        let needs_drop = match kind {
            DropKind::Value => {
                let ty = self.local_decls[local.index()].ty;
                if !self.needs_drop(ty) {
                    return;
                }
                true
            }
            DropKind::Storage => {
                assert!(
                    local.index() > self.arg_count,
                    "arguments' storage never ends"
                );
                false
            }
        };
        let range = self.scope_end(region_scope);
        for scope in self.scopes.scopes.iter_mut().rev() {
            // A new value drop changes what unwinding through this scope
            // and those inside it drops.
            if needs_drop {
                scope.cached_unwind_block = None;
            }
            if scope.region_scope == region_scope {
                let source_info = SourceInfo {
                    range,
                    scope: scope.source_scope,
                };
                scope.drops.push(DropData {
                    source_info,
                    local,
                    kind,
                });
                return;
            }
        }
        panic!("{region_scope:?} is on the scope stack to drop {local:?} in");
    }

    /// Records that the operands moved locals into a call, so the normal
    /// way out of the innermost scope does not drop them again.
    pub(super) fn record_operands_moved<'o>(
        &mut self,
        operands: impl IntoIterator<Item = &'o Operand>,
    ) {
        let scope = self
            .scopes
            .scopes
            .last_mut()
            .expect("a scope is on the stack");
        for operand in operands {
            if let Operand::Move(place) = operand
                && let Some(local) = place.as_local()
                && scope
                    .drops
                    .iter()
                    .any(|drop| drop.local == local && drop.kind == DropKind::Value)
            {
                scope.moved_locals.push(local);
            }
        }
    }

    /// Unschedules the drops of an arm's pattern and guard scopes: each
    /// alternative of an or-pattern builds the guard again, and only the
    /// last one's drops stay.
    pub(super) fn clear_match_arm_and_guard_scopes(&mut self, region_scope: Scope) {
        let [.., arm_scope, guard_scope] = &mut self.scopes.scopes[..] else {
            unreachable!("an arm with a guard has a pattern and a guard scope")
        };
        assert_eq!(arm_scope.region_scope, region_scope);
        assert_eq!(guard_scope.region_scope.data, ScopeData::MatchGuard);
        assert_eq!(guard_scope.region_scope.node, region_scope.node);
        for scope in [arm_scope, guard_scope] {
            scope.drops.clear();
            scope.cached_unwind_block = None;
        }
    }

    /// Where drops at the end of `scope` are attributed: its last
    /// character.
    fn scope_end(&self, scope: Scope) -> TextRange {
        let end = self.scope_range(scope).end();
        TextRange::new(end, end)
    }

    /// The source a scope covers.
    pub(super) fn scope_range(&self, scope: Scope) -> TextRange {
        let hir = self.hir;
        match scope.node {
            ScopeNode::Expr(expr) | ScopeNode::Block(expr) => hir.expr_ranges[expr],
            ScopeNode::Stmt { block, index } => {
                let bluing_hir::body::Expr::Block(block) = &hir.exprs[block] else {
                    unreachable!("a statement is in a block")
                };
                match &block.stmts[index as usize] {
                    bluing_hir::body::Stmt::Expr { expr, .. } => hir.expr_ranges[*expr],
                    bluing_hir::body::Stmt::Let {
                        pat,
                        init,
                        else_branch,
                        ..
                    } => {
                        let start = hir.pat_ranges.get(*pat).copied().unwrap_or_default();
                        let end = else_branch
                            .or(*init)
                            .map_or(start, |expr| hir.expr_ranges[expr]);
                        start.cover(end)
                    }
                }
            }
            ScopeNode::Pat(pat) => hir.pat_ranges.get(pat).copied().unwrap_or_default(),
            ScopeNode::Arm { match_expr, index } => {
                let bluing_hir::body::Expr::Match { arms, .. } = &hir.exprs[match_expr] else {
                    unreachable!("an arm is in a match")
                };
                let arm = &arms[index as usize];
                let start = hir.pat_ranges.get(arm.pat).copied().unwrap_or_default();
                start.cover(hir.expr_ranges[arm.body])
            }
            ScopeNode::Body => hir.expr_ranges[hir.root],
        }
    }
}
