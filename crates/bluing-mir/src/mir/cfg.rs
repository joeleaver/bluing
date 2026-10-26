//! The control-flow graph of a body, as the analyses on MIR see it: every
//! edge, also those only borrow checking follows (`FalseEdge`'s imaginary
//! target, unwinding), and which locals are live for the whole call.

use super::{BasicBlock, Body, StatementKind, TerminatorKind, UnwindAction};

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
}

impl Body {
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
