//! Unwinding: the drops due if a panic starts, as cleanup blocks. Panics
//! abort, so these never run, but borrow checking sees the values they
//! drop as used, as rustc's does.

use bluing_base::TextRange;

use super::drop_tree::{DropIdx, DropTree, ROOT_NODE, TreeKind};
use super::{DropKind, Scopes};
use crate::build::{BlockAnd, BlockAndExt, Builder};
use crate::mir::{AssertKind, BasicBlock, Operand, Place, Rvalue, TerminatorKind, UnwindAction};
use crate::scope::Scope;

impl Builder<'_, '_> {
    /// The unwind tree node that drops what is live if a panic starts
    /// here.
    pub(super) fn diverge_cleanup(&mut self) -> DropIdx {
        let topmost = self.scopes.topmost();
        self.diverge_cleanup_target(topmost)
    }

    /// The unwind tree node that drops what the scopes up to `target_scope`
    /// hold.
    pub(super) fn diverge_cleanup_target(&mut self, target_scope: Scope) -> DropIdx {
        let target = self.scopes.scope_index(target_scope);
        let (uncached, mut cached_drop) = self.scopes.scopes[..=target]
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, scope)| scope.cached_unwind_block.map(|block| (index + 1, block)))
            .unwrap_or((0, ROOT_NODE));
        if uncached > target {
            return cached_drop;
        }
        let Scopes {
            scopes,
            unwind_drops,
            ..
        } = &mut self.scopes;
        let unwind_drops = unwind_drops.get_or_insert_with(DropTree::new);
        for scope in &mut scopes[uncached..=target] {
            for drop in &scope.drops {
                if drop.kind == DropKind::Value {
                    cached_drop = unwind_drops.add_drop(*drop, cached_drop);
                }
            }
            scope.cached_unwind_block = Some(cached_drop);
        }
        cached_drop
    }

    /// Gives the terminator of `start`, which can panic, its unwind path.
    pub(in crate::build) fn diverge_from(&mut self, start: BasicBlock) {
        debug_assert!(matches!(
            self.cfg
                .block_data(start)
                .terminator
                .as_ref()
                .map(|t| &t.kind),
            Some(
                TerminatorKind::Assert { .. }
                    | TerminatorKind::Call { .. }
                    | TerminatorKind::Drop { .. }
                    | TerminatorKind::FalseUnwind { .. }
            )
        ));
        let next = self.diverge_cleanup();
        self.scopes.unwind_drops().add_entry_point(start, next);
    }

    /// `place = value`, dropping the old value of `place` first.
    pub(in crate::build) fn build_drop_and_replace(
        &mut self,
        block: BasicBlock,
        range: TextRange,
        place: Place,
        value: Rvalue,
    ) -> BlockAnd<()> {
        let assign = self.cfg.start_new_block();
        self.cfg.push_assign(
            assign,
            self.source_info(range),
            place.clone(),
            value.clone(),
        );
        // If the drop panics, the place is still assigned.
        let assign_unwind = self.cfg.start_new_cleanup_block();
        self.cfg
            .push_assign(assign_unwind, self.source_info(range), place.clone(), value);
        self.cfg.terminate(
            block,
            self.source_info(range),
            TerminatorKind::Drop {
                place,
                target: assign,
                unwind: UnwindAction::Cleanup(assign_unwind),
                replace: true,
            },
        );
        self.diverge_from(block);
        assign.unit()
    }

    /// Panics with `msg` unless `cond` is `expected`; returns the block
    /// where building continues when it is.
    pub(in crate::build) fn assert(
        &mut self,
        block: BasicBlock,
        cond: Operand,
        expected: bool,
        msg: AssertKind,
        range: TextRange,
    ) -> BasicBlock {
        let success = self.cfg.start_new_block();
        self.cfg.terminate(
            block,
            self.source_info(range),
            TerminatorKind::Assert {
                cond,
                expected,
                msg: Box::new(msg),
                target: success,
                unwind: UnwindAction::Continue,
            },
        );
        self.diverge_from(block);
        success
    }

    /// Builds the unwind tree, whose root resumes unwinding.
    pub(in crate::build) fn build_drop_trees(&mut self) {
        let Some(mut drops) = self.scopes.unwind_drops.take() else {
            return;
        };
        let blocks = drops.build_mir(&mut self.cfg, TreeKind::Unwind, None);
        if let Some(resume) = blocks[ROOT_NODE.0 as usize] {
            let range = self.hir.expr_ranges[self.hir.root];
            self.cfg.terminate(
                resume,
                self.source_info(range),
                TerminatorKind::UnwindResume,
            );
        }
    }
}
