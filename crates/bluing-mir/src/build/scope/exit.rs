//! Leaving scopes other than by falling through: `break`, `continue` and
//! `return` leave a breakable scope, a failed condition the `then` part of
//! an if-then scope. Each records the drops of the scopes it leaves in a
//! drop tree of its target, built once the target is done.

use std::mem;

use bluing_base::TextRange;

use super::drop_tree::{DropTree, ROOT_NODE, TreeKind};
use super::{BreakableScope, BreakableTarget, DropKind, IfThenScope, Scopes};
use crate::build::{BlockAnd, BlockAndExt, Builder};
use crate::mir::{BasicBlock, Place, SourceInfo, TerminatorKind};
use crate::scope::Scope;
use crate::thir::ExprId;

impl Builder<'_, '_> {
    /// Builds `f` inside a loop or labeled block (or the function body),
    /// which `break` leaves to `break_destination`; with `loop_block`, a
    /// loop, which `continue` goes back to the start of.
    pub(in crate::build) fn in_breakable_scope(
        &mut self,
        loop_block: Option<BasicBlock>,
        break_destination: Place,
        f: impl FnOnce(&mut Self) -> Option<BlockAnd<()>>,
    ) -> BlockAnd<()> {
        let region_scope = self.scopes.topmost();
        self.scopes.breakable_scopes.push(BreakableScope {
            region_scope,
            break_destination,
            break_drops: DropTree::new(),
            continue_drops: loop_block.map(|_| DropTree::new()),
        });
        let normal_exit = f(self);
        let breakable = self.scopes.breakable_scopes.pop().expect("pushed above");
        assert_eq!(breakable.region_scope, region_scope);
        let break_block = self.build_exit_tree(breakable.break_drops, region_scope, None);
        if let Some(drops) = breakable.continue_drops {
            let _ = self.build_exit_tree(drops, region_scope, loop_block);
        }
        match (normal_exit, break_block) {
            (Some(block), None) | (None, Some(block)) => block,
            (None, None) => self.cfg.start_new_block().unit(),
            (Some(normal), Some(exit)) => {
                let target = self.cfg.start_new_block();
                let range = self.scope_range(region_scope);
                self.cfg
                    .goto(normal.into_block(), self.source_info(range), target);
                self.cfg
                    .goto(exit.into_block(), self.source_info(range), target);
                target.unit()
            }
        }
    }

    /// Builds `f`, the condition and `then` part of an `if` or a match
    /// guard, whose drops on the ways to the `else` part leave the scopes
    /// inside `region_scope`. Returns the `then` and `else` blocks.
    pub(in crate::build) fn in_if_then_scope(
        &mut self,
        region_scope: Scope,
        f: impl FnOnce(&mut Self) -> BlockAnd<()>,
    ) -> (BasicBlock, BasicBlock) {
        let scope = IfThenScope {
            region_scope,
            else_drops: DropTree::new(),
        };
        let previous = self.scopes.if_then_scope.replace(scope);
        let then_block = f(self).into_block();
        let if_then = mem::replace(&mut self.scopes.if_then_scope, previous)
            .expect("the if-then scope is still there");
        assert_eq!(if_then.region_scope, region_scope);
        let else_block = match self.build_exit_tree(if_then.else_drops, region_scope, None) {
            Some(block) => block.into_block(),
            None => self.cfg.start_new_block(),
        };
        (then_block, else_block)
    }

    /// Leaves `block` for `target`: builds the `break` value into the
    /// target's destination and records the drops of the scopes left.
    pub(in crate::build) fn break_scope(
        &mut self,
        mut block: BasicBlock,
        value: Option<ExprId>,
        target: BreakableTarget,
        range: TextRange,
    ) -> BlockAnd<()> {
        let find = |scopes: &Scopes, scope: Scope| {
            scopes
                .breakable_scopes
                .iter()
                .rposition(|breakable| breakable.region_scope == scope)
                .expect("a `break` is inside its target")
        };
        let (break_index, destination) = match target {
            BreakableTarget::Return => (
                0,
                Some(self.scopes.breakable_scopes[0].break_destination.clone()),
            ),
            BreakableTarget::Break(scope) => {
                let index = find(&self.scopes, scope);
                let destination = self.scopes.breakable_scopes[index]
                    .break_destination
                    .clone();
                (index, Some(destination))
            }
            BreakableTarget::Continue(scope) => (find(&self.scopes, scope), None),
        };
        match (&destination, value) {
            (Some(destination), Some(value)) => {
                block = self
                    .expr_into_dest(destination.clone(), block, value)
                    .into_block();
            }
            (Some(destination), None) => {
                let unit = self.cx.interner.unit();
                self.cfg.push_assign_unit(
                    block,
                    self.source_info(range),
                    destination.clone(),
                    unit,
                );
            }
            (None, Some(_)) => unreachable!("`continue` takes no value"),
            (None, None) => {}
        }
        let region_scope = self.scopes.breakable_scopes[break_index].region_scope;
        let scope_index = self.scopes.scope_index(region_scope);
        let Scopes {
            scopes,
            breakable_scopes,
            ..
        } = &mut self.scopes;
        let breakable = &mut breakable_scopes[break_index];
        let drops = match destination {
            Some(_) => &mut breakable.break_drops,
            None => breakable
                .continue_drops
                .as_mut()
                .expect("`continue` targets a loop"),
        };
        let mut drop_idx = ROOT_NODE;
        for scope in &scopes[scope_index + 1..] {
            for drop in &scope.drops {
                drop_idx = drops.add_drop(*drop, drop_idx);
            }
        }
        drops.add_entry_point(block, drop_idx);
        // A placeholder, which linking the drop tree replaces with a jump.
        self.cfg
            .terminate(block, self.source_info(range), TerminatorKind::UnwindResume);
        self.cfg.start_new_block().unit()
    }

    /// Leaves `block` for the `else` of the innermost if-then scope.
    pub(in crate::build) fn break_for_else(&mut self, block: BasicBlock, source_info: SourceInfo) {
        let target = self
            .scopes
            .if_then_scope
            .as_ref()
            .expect("an if-then scope encloses the condition")
            .region_scope;
        let scope_index = self.scopes.scope_index(target);
        let Scopes {
            scopes,
            if_then_scope,
            ..
        } = &mut self.scopes;
        let drops = &mut if_then_scope.as_mut().expect("checked above").else_drops;
        let mut drop_idx = ROOT_NODE;
        for scope in &scopes[scope_index + 1..] {
            for drop in &scope.drops {
                drop_idx = drops.add_drop(*drop, drop_idx);
            }
        }
        drops.add_entry_point(block, drop_idx);
        // A placeholder, which linking the drop tree replaces with a jump.
        self.cfg
            .terminate(block, source_info, TerminatorKind::UnwindResume);
    }

    /// Builds the drops of a `break`, `continue` or `else` drop tree, whose
    /// root is `continue_block` (for `continue`) or a new block, linking
    /// its value drops into the unwind tree.
    pub(super) fn build_exit_tree(
        &mut self,
        mut drops: DropTree,
        else_scope: Scope,
        continue_block: Option<BasicBlock>,
    ) -> Option<BlockAnd<()>> {
        let blocks = drops.build_mir(&mut self.cfg, TreeKind::Exit, continue_block);
        if drops
            .drop_nodes
            .iter()
            .any(|node| node.data.kind == DropKind::Value)
        {
            let unwind_target = self.diverge_cleanup_target(else_scope);
            let unwind_drops = self.scopes.unwind_drops();
            let mut unwind_indices = vec![unwind_target];
            for (index, node) in drops.drop_nodes.iter().enumerate().skip(1) {
                let next = unwind_indices[node.next.0 as usize];
                match node.data.kind {
                    DropKind::Storage => unwind_indices.push(next),
                    DropKind::Value => {
                        let unwind_drop = unwind_drops.add_drop(node.data, next);
                        let block = blocks[index].expect("a value drop has a block");
                        unwind_drops.add_entry_point(block, next);
                        unwind_indices.push(unwind_drop);
                    }
                }
            }
        }
        blocks[ROOT_NODE.0 as usize].map(BlockAndExt::unit)
    }
}
