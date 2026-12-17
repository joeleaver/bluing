//! The control-flow graph of a body, as the analyses on MIR see it: every
//! edge, also those only borrow checking follows (`FalseEdge`'s imaginary
//! target, unwinding), and which locals are live for the whole call.

use super::{BasicBlock, Body, START_BLOCK, StatementKind, TerminatorKind, UnwindAction};

impl TerminatorKind {
    /// The blocks this terminator may go to.
    pub fn successors(&self) -> Vec<BasicBlock> {
        let mut succs = Vec::new();
        let unwind = |action: &UnwindAction, succs: &mut Vec<BasicBlock>| {
            if let UnwindAction::Cleanup(block) = action {
                succs.push(*block);
            }
        };
        match self {
            TerminatorKind::Goto { target } => succs.push(*target),
            TerminatorKind::SwitchInt { targets, .. } => {
                succs.extend(targets.values.iter().map(|(_, block)| *block));
                succs.push(targets.otherwise);
            }
            TerminatorKind::UnwindResume | TerminatorKind::Return | TerminatorKind::Unreachable => {
            }
            TerminatorKind::Drop {
                target,
                unwind: action,
                ..
            }
            | TerminatorKind::Assert {
                target,
                unwind: action,
                ..
            } => {
                succs.push(*target);
                unwind(action, &mut succs);
            }
            TerminatorKind::Call {
                target,
                unwind: action,
                ..
            } => {
                succs.extend(*target);
                unwind(action, &mut succs);
            }
            TerminatorKind::FalseEdge {
                real_target,
                imaginary_target,
            } => succs.extend([*real_target, *imaginary_target]),
            TerminatorKind::FalseUnwind {
                real_target,
                unwind: action,
            } => {
                succs.push(*real_target);
                unwind(action, &mut succs);
            }
        }
        succs
    }

    /// Calls `f` with each block this terminator may go to, in the order
    /// of [`TerminatorKind::successors`], to change it.
    pub fn successors_mut(&mut self, mut f: impl FnMut(&mut BasicBlock)) {
        let unwind = |action: &mut UnwindAction, f: &mut dyn FnMut(&mut BasicBlock)| {
            if let UnwindAction::Cleanup(block) = action {
                f(block);
            }
        };
        match self {
            TerminatorKind::Goto { target } => f(target),
            TerminatorKind::SwitchInt { targets, .. } => {
                targets.values.iter_mut().for_each(|(_, block)| f(block));
                f(&mut targets.otherwise);
            }
            TerminatorKind::UnwindResume | TerminatorKind::Return | TerminatorKind::Unreachable => {
            }
            TerminatorKind::Drop {
                target,
                unwind: action,
                ..
            }
            | TerminatorKind::Assert {
                target,
                unwind: action,
                ..
            } => {
                f(target);
                unwind(action, &mut f);
            }
            TerminatorKind::Call {
                target,
                unwind: action,
                ..
            } => {
                if let Some(target) = target {
                    f(target);
                }
                unwind(action, &mut f);
            }
            TerminatorKind::FalseEdge {
                real_target,
                imaginary_target,
            } => {
                f(real_target);
                f(imaginary_target);
            }
            TerminatorKind::FalseUnwind {
                real_target,
                unwind: action,
            } => {
                f(real_target);
                unwind(action, &mut f);
            }
        }
    }
}

impl Body {
    /// Where the terminator of `block` is.
    pub fn terminator_loc(&self, block: BasicBlock) -> crate::mir::Location {
        crate::mir::Location {
            block,
            statement_index: self.block(block).statements.len(),
        }
    }

    /// Whether each block can be reached from the start.
    pub fn reachable_blocks(&self) -> Vec<bool> {
        let mut reachable = vec![false; self.basic_blocks.len()];
        let mut stack = vec![BasicBlock(0)];
        while let Some(block) = stack.pop() {
            if std::mem::replace(&mut reachable[block.index()], true) {
                continue;
            }
            stack.extend(self.block(block).terminator().kind.successors());
        }
        reachable
    }

    /// The reachable blocks in reverse postorder, as rustc's traversal
    /// orders them: a depth-first search that follows each block's last
    /// successor first.
    pub fn reverse_postorder(&self) -> Vec<BasicBlock> {
        let mut visited = vec![false; self.basic_blocks.len()];
        // The blocks being visited, each with the successors not followed
        // yet.
        let mut stack: Vec<(BasicBlock, Vec<BasicBlock>)> = Vec::new();
        let mut order = Vec::new();
        let mut visit = |block: BasicBlock, stack: &mut Vec<(BasicBlock, Vec<BasicBlock>)>| {
            if !std::mem::replace(&mut visited[block.index()], true) {
                stack.push((block, self.block(block).terminator().kind.successors()));
            }
        };
        visit(START_BLOCK, &mut stack);
        loop {
            while let Some(block) = stack.last_mut().and_then(|(_, succs)| succs.pop()) {
                visit(block, &mut stack);
            }
            let Some((block, _)) = stack.pop() else {
                break;
            };
            order.push(block);
        }
        order.reverse();
        order
    }

    /// The locals no `StorageLive` or `StorageDead` mentions: they are
    /// live for the whole call (rustc's `always_storage_live_locals`).
    pub fn always_storage_live_locals(&self) -> Vec<bool> {
        let mut live = vec![true; self.local_decls.len()];
        for block in &self.basic_blocks {
            for statement in &block.statements {
                if let StatementKind::StorageLive(local) | StatementKind::StorageDead(local) =
                    statement.kind
                {
                    live[local.index()] = false;
                }
            }
        }
        live
    }
}
impl Body {
    /// The blocks each block is a successor of, in block order (rustc's
    /// `BasicBlocks::predecessors`).
    pub fn predecessors(&self) -> Vec<Vec<BasicBlock>> {
        let mut predecessors = vec![Vec::new(); self.basic_blocks.len()];
        for (index, block) in self.basic_blocks.iter().enumerate() {
            for successor in block.terminator().kind.successors() {
                predecessors[successor.index()].push(BasicBlock(index as u32));
            }
        }
        predecessors
    }
}

/// A body's control-flow graph, with its predecessors computed once.
pub struct BodyGraph<'b> {
    body: &'b Body,
    predecessors: Vec<Vec<BasicBlock>>,
}

impl<'b> BodyGraph<'b> {
    pub fn new(body: &'b Body) -> Self {
        BodyGraph {
            body,
            predecessors: body.predecessors(),
        }
    }
}

impl crate::graph::ControlFlowGraph for BodyGraph<'_> {
    fn num_nodes(&self) -> usize {
        self.body.basic_blocks.len()
    }

    fn start_node(&self) -> BasicBlock {
        START_BLOCK
    }

    fn successors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        self.body
            .block(node)
            .terminator()
            .kind
            .successors()
            .into_iter()
    }

    fn predecessors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        self.predecessors[node.index()].iter().copied()
    }
}
