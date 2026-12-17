//! Where evaluation counts steps, as rustc's `ctfe_limit` pass places its
//! counters: in each block that ends in a call, or that jumps back to a
//! block dominating it (a loop). rustc runs the pass after removing the
//! edges only borrow checking sees, so the graph here has only real
//! edges.

use crate::mir::{BasicBlock, Body, TerminatorKind, UnwindAction};

/// Whether each block of `body` counts a step.
pub fn counter_blocks(body: &Body) -> Vec<bool> {
    let successors: Vec<Vec<usize>> = body
        .basic_blocks
        .iter()
        .map(|block| real_successors(&block.terminator().kind))
        .collect();
    let dominators = dominators(&successors);
    successors
        .iter()
        .enumerate()
        .map(|(block, succs)| {
            let call = matches!(
                body.basic_blocks[block].terminator().kind,
                TerminatorKind::Call { .. }
            );
            let reachable = dominators[block].is_some();
            let back_edge = reachable
                && succs
                    .iter()
                    .any(|&succ| dominates(&dominators, succ, block));
            call || back_edge
        })
        .collect()
}

/// The blocks a terminator may go to, but the edges only borrow checking
/// sees.
fn real_successors(kind: &TerminatorKind) -> Vec<usize> {
    let mut succs = Vec::new();
    let unwind = |action: &UnwindAction, succs: &mut Vec<usize>| {
        if let UnwindAction::Cleanup(block) = action {
            succs.push(block.index());
        }
    };
    match kind {
        TerminatorKind::Goto { target } => succs.push(target.index()),
        TerminatorKind::SwitchInt { targets, .. } => {
            succs.extend(targets.values.iter().map(|(_, block)| block.index()));
            succs.push(targets.otherwise.index());
        }
        TerminatorKind::UnwindResume | TerminatorKind::Return | TerminatorKind::Unreachable => {}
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
            succs.push(target.index());
            unwind(action, &mut succs);
        }
        TerminatorKind::Call {
            target,
            unwind: action,
            ..
        } => {
            succs.extend(target.map(BasicBlock::index));
            unwind(action, &mut succs);
        }
        TerminatorKind::FalseEdge { real_target, .. }
        | TerminatorKind::FalseUnwind { real_target, .. } => succs.push(real_target.index()),
    }
    succs
}

/// The immediate dominator of each block reachable from the start (the
/// start its own), by the iterative algorithm of Cooper, Harvey and
/// Kennedy over reverse postorder.
fn dominators(successors: &[Vec<usize>]) -> Vec<Option<usize>> {
    let count = successors.len();
    let mut postorder = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    // An explicit stack: (block, next successor to visit).
    let mut stack = vec![(0usize, 0usize)];
    visited[0] = true;
    while let Some(&mut (block, ref mut next)) = stack.last_mut() {
        if let Some(&succ) = successors[block].get(*next) {
            *next += 1;
            if !visited[succ] {
                visited[succ] = true;
                stack.push((succ, 0));
            }
        } else {
            postorder.push(block);
            stack.pop();
        }
    }
    let mut order = vec![usize::MAX; count];
    for (index, &block) in postorder.iter().enumerate() {
        order[block] = index;
    }
    let mut predecessors = vec![Vec::new(); count];
    for (block, succs) in successors.iter().enumerate() {
        if visited[block] {
            for &succ in succs {
                predecessors[succ].push(block);
            }
        }
    }
    let mut idom: Vec<Option<usize>> = vec![None; count];
    idom[0] = Some(0);
    let intersect = |idom: &[Option<usize>], mut a: usize, mut b: usize| {
        while a != b {
            while order[a] < order[b] {
                a = idom[a].expect("processed");
            }
            while order[b] < order[a] {
                b = idom[b].expect("processed");
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &block in postorder.iter().rev().skip(1) {
            let mut new_idom = None;
            for &pred in &predecessors[block] {
                if idom[pred].is_some() {
                    new_idom = Some(match new_idom {
                        None => pred,
                        Some(current) => intersect(&idom, pred, current),
                    });
                }
            }
            if new_idom.is_some() && idom[block] != new_idom {
                idom[block] = new_idom;
                changed = true;
            }
        }
    }
    idom
}

/// Whether `a` dominates `b` (both reachable).
fn dominates(idom: &[Option<usize>], a: usize, b: usize) -> bool {
    if idom[a].is_none() {
        return false;
    }
    let mut block = b;
    loop {
        if block == a {
            return true;
        }
        match idom[block] {
            Some(parent) if parent != block => block = parent,
            _ => return false,
        }
    }
}
