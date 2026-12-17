//! Drop trees: the drops on the ways out of scopes that are built once
//! every way is known (`break`, `continue` and `return`, the `else` of an
//! `if let` chain, and unwinding), sharing the drops paths have in common.

use std::collections::HashMap;

use bluing_base::TextRange;

use super::{DropData, DropKind};
use crate::build::cfg::Cfg;
use crate::mir::{
    BasicBlock, Local, Place, SourceInfo, StatementKind, TerminatorKind, UnwindAction,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::build) struct DropIdx(pub(in crate::build) u32);

/// The root, which is no drop: where the tree's paths end.
pub(in crate::build) const ROOT_NODE: DropIdx = DropIdx(0);

/// A tree of drops whose MIR is built later: each node drops one value (or
/// ends one local's storage) and continues at its `next` node, towards the
/// root.
#[derive(Debug)]
pub(in crate::build) struct DropTree {
    pub(in crate::build) drop_nodes: Vec<DropNode>,
    /// The node with a given next node and local, to share it.
    existing_drops: HashMap<(DropIdx, Local), DropIdx>,
    /// Blocks outside the tree that enter it, at a node.
    entry_points: Vec<(DropIdx, BasicBlock)>,
}

#[derive(Debug)]
pub(in crate::build) struct DropNode {
    pub(in crate::build) data: DropData,
    pub(in crate::build) next: DropIdx,
}

/// How a drop tree's blocks are made and entered.
#[derive(Clone, Copy)]
pub(in crate::build) enum TreeKind {
    /// The drops of `break`, `continue`, `return` and `else` paths: their
    /// entries are jumps.
    Exit,
    /// The drops of unwinding: cleanup blocks, entered by the unwind edges
    /// of terminators that can panic.
    Unwind,
}

impl DropTree {
    pub(in crate::build) fn new() -> DropTree {
        let root = DropData {
            source_info: SourceInfo::outermost(TextRange::default()),
            local: Local(u32::MAX),
            kind: DropKind::Storage,
        };
        DropTree {
            drop_nodes: vec![DropNode {
                data: root,
                next: DropIdx(u32::MAX),
            }],
            existing_drops: HashMap::new(),
            entry_points: Vec::new(),
        }
    }

    /// The node dropping `data` and continuing at `next`: an existing one,
    /// or a new one.
    pub(in crate::build) fn add_drop(&mut self, data: DropData, next: DropIdx) -> DropIdx {
        let nodes = &mut self.drop_nodes;
        *self
            .existing_drops
            .entry((next, data.local))
            .or_insert_with(|| {
                let index = DropIdx(nodes.len() as u32);
                nodes.push(DropNode { data, next });
                index
            })
    }

    /// Makes `from` enter the tree at `to` once it is built.
    pub(in crate::build) fn add_entry_point(&mut self, from: BasicBlock, to: DropIdx) {
        debug_assert!((to.0 as usize) < self.drop_nodes.len());
        self.entry_points.push((to, from));
    }

    /// Builds the tree's blocks, the root's being `root_block` if given,
    /// and links its entry points. Returns each node's block, if it has one.
    pub(in crate::build) fn build_mir(
        &mut self,
        cfg: &mut Cfg,
        kind: TreeKind,
        root_block: Option<BasicBlock>,
    ) -> Vec<Option<BasicBlock>> {
        let blocks = self.assign_blocks(cfg, kind, root_block);
        self.link_blocks(cfg, &blocks);
        blocks
    }

    /// Gives a block to each node that needs one: storage ends share a
    /// block with what follows them when only one path reaches them.
    fn assign_blocks(
        &mut self,
        cfg: &mut Cfg,
        kind: TreeKind,
        root_block: Option<BasicBlock>,
    ) -> Vec<Option<BasicBlock>> {
        #[derive(Clone, Copy)]
        enum Block {
            /// Unreachable.
            None,
            /// Reached only through the storage end at this node.
            Shares(DropIdx),
            /// Reached in several ways, from outside the tree, or after a
            /// value's drop.
            Own,
        }
        let count = self.drop_nodes.len();
        let mut blocks: Vec<Option<BasicBlock>> = vec![None; count];
        blocks[ROOT_NODE.0 as usize] = root_block;
        let mut needs_block = vec![Block::None; count];
        if root_block.is_some() {
            needs_block[ROOT_NODE.0 as usize] = Block::Own;
        }
        // Sorted, so only the last entry needs checking.
        self.entry_points.sort();
        for index in (0..count).rev() {
            let drop_idx = DropIdx(index as u32);
            if self
                .entry_points
                .last()
                .is_some_and(|entry| entry.0 == drop_idx)
            {
                let block = *blocks[index].get_or_insert_with(|| make_block(cfg, kind));
                needs_block[index] = Block::Own;
                while let Some((_, entry_block)) =
                    self.entry_points.pop_if(|entry| entry.0 == drop_idx)
                {
                    link_entry_point(cfg, kind, entry_block, block);
                }
            }
            match needs_block[index] {
                Block::None => continue,
                Block::Own => {
                    blocks[index].get_or_insert_with(|| make_block(cfg, kind));
                }
                Block::Shares(pred) => blocks[index] = blocks[pred.0 as usize],
            }
            let node = &self.drop_nodes[index];
            if node.data.kind == DropKind::Value {
                needs_block[node.next.0 as usize] = Block::Own;
            } else if drop_idx != ROOT_NODE {
                match &mut needs_block[node.next.0 as usize] {
                    pred @ Block::None => *pred = Block::Shares(drop_idx),
                    pred @ Block::Shares(_) => *pred = Block::Own,
                    Block::Own => {}
                }
            }
        }
        assert!(self.entry_points.is_empty());
        blocks
    }

    fn link_blocks(&self, cfg: &mut Cfg, blocks: &[Option<BasicBlock>]) {
        for (index, node) in self.drop_nodes.iter().enumerate().rev() {
            let Some(block) = blocks[index] else {
                continue;
            };
            match node.data.kind {
                DropKind::Value => {
                    let target = blocks[node.next.0 as usize].expect("the next node has a block");
                    cfg.terminate(
                        block,
                        node.data.source_info,
                        TerminatorKind::Drop {
                            place: Place::local(node.data.local),
                            target,
                            // Linking the unwind tree sets it, where needed.
                            unwind: UnwindAction::Terminate,
                            replace: false,
                        },
                    );
                }
                DropKind::Storage if DropIdx(index as u32) == ROOT_NODE => {}
                DropKind::Storage => {
                    cfg.push(
                        block,
                        node.data.source_info,
                        StatementKind::StorageDead(node.data.local),
                    );
                    let target = blocks[node.next.0 as usize].expect("the next node has a block");
                    if target != block {
                        cfg.goto(block, node.data.source_info, target);
                    }
                }
            }
        }
    }
}

fn make_block(cfg: &mut Cfg, kind: TreeKind) -> BasicBlock {
    match kind {
        TreeKind::Exit => cfg.start_new_block(),
        TreeKind::Unwind => cfg.start_new_cleanup_block(),
    }
}

/// Makes `from`, outside the tree, enter it at `to`.
fn link_entry_point(cfg: &mut Cfg, kind: TreeKind, from: BasicBlock, to: BasicBlock) {
    let terminator = cfg
        .block_data_mut(from)
        .terminator
        .as_mut()
        .expect("an entry point is terminated");
    match kind {
        TreeKind::Exit => {
            // `break_scope` and `break_for_else` left a placeholder.
            assert!(
                matches!(terminator.kind, TerminatorKind::UnwindResume),
                "an exit enters its drop tree from its placeholder"
            );
            terminator.kind = TerminatorKind::Goto { target: to };
        }
        TreeKind::Unwind => match &mut terminator.kind {
            TerminatorKind::Drop { unwind, .. } => {
                if let UnwindAction::Cleanup(cleanup) = *unwind {
                    // The assignment after a drop-and-replace unwinds on.
                    let source_info = terminator.source_info;
                    cfg.goto(cleanup, source_info, to);
                } else {
                    *unwind = UnwindAction::Cleanup(to);
                }
            }
            TerminatorKind::Call { unwind, .. }
            | TerminatorKind::Assert { unwind, .. }
            | TerminatorKind::FalseUnwind { unwind, .. } => *unwind = UnwindAction::Cleanup(to),
            other => unreachable!("{other:?} cannot unwind"),
        },
    }
}
