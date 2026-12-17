//! Simplifying the control-flow graph, as rustc's `SimplifyCfg` does on
//! MIR once built, after promotion and after borrow checking: `nop`s go,
//! chains of empty blocks that only `goto` collapse, a block that is the
//! only successor of its only predecessor merges into it, and blocks
//! nothing reaches go (empty `unreachable` blocks become one). Branches
//! whose targets are all the same stay, as rustc keeps the reads they
//! make until MIR is lowered for code generation.

use bluing_base::TextRange;

use crate::mir::{
    BasicBlock, BasicBlockData, Body, SourceInfo, StatementKind, Terminator, TerminatorKind,
};

pub fn simplify_cfg(body: &mut Body) {
    CfgSimplifier::new(body).simplify();
    remove_dead_blocks(body);
}

struct CfgSimplifier<'a> {
    basic_blocks: &'a mut Vec<BasicBlockData>,
    /// How many edges from reachable blocks go to each block (the start
    /// counts one).
    pred_count: Vec<u32>,
}

impl<'a> CfgSimplifier<'a> {
    fn new(body: &'a mut Body) -> Self {
        let mut pred_count = vec![0; body.basic_blocks.len()];
        pred_count[0] = 1;
        let reachable = body.reachable_blocks();
        for (block, data) in body.basic_blocks.iter().enumerate() {
            if reachable[block] {
                for succ in data.terminator().kind.successors() {
                    pred_count[succ.index()] += 1;
                }
            }
        }
        CfgSimplifier {
            basic_blocks: &mut body.basic_blocks,
            pred_count,
        }
    }

    fn simplify(mut self) {
        for block in self.basic_blocks.iter_mut() {
            block
                .statements
                .retain(|statement| !matches!(statement.kind, StatementKind::Nop));
        }
        let mut merged_blocks = Vec::new();
        loop {
            let mut changed = false;
            for block in 0..self.basic_blocks.len() {
                if self.pred_count[block] == 0 {
                    continue;
                }
                let mut terminator = self.basic_blocks[block]
                    .terminator
                    .take()
                    .expect("every block is terminated");
                terminator.kind.successors_mut(|succ| {
                    self.collapse_goto_chain(succ, &mut changed);
                });
                merged_blocks.clear();
                while self.merge_successor(&mut merged_blocks, &mut terminator) {
                    changed = true;
                }
                let mut statements = std::mem::take(&mut self.basic_blocks[block].statements);
                for &from in &merged_blocks {
                    statements.append(&mut self.basic_blocks[from.index()].statements);
                }
                self.basic_blocks[block].statements = statements;
                self.basic_blocks[block].terminator = Some(terminator);
            }
            if !changed {
                break;
            }
        }
    }

    /// The terminator of `block` if it is an empty block that only goes
    /// to another (none while the block is being simplified: in a loop of
    /// such blocks, the loop collapses to where it is entered).
    fn take_terminator_if_simple_goto(&mut self, block: BasicBlock) -> Option<Terminator> {
        let data = &mut self.basic_blocks[block.index()];
        match &data.terminator {
            Some(Terminator {
                kind: TerminatorKind::Goto { .. },
                ..
            }) if data.statements.is_empty() => data.terminator.take(),
            _ => None,
        }
    }

    /// Makes `start` and the blocks of the chain of empty `goto` blocks
    /// from it go to where the chain ends.
    fn collapse_goto_chain(&mut self, start: &mut BasicBlock, changed: &mut bool) {
        let mut terminators = Vec::new();
        let mut current = *start;
        while let Some(terminator) = self.take_terminator_if_simple_goto(current) {
            let TerminatorKind::Goto { target } = terminator.kind else {
                unreachable!("a simple goto");
            };
            terminators.push((current, terminator));
            current = target;
        }
        let last = current;
        *changed |= *start != last;
        *start = last;
        while let Some((current, mut terminator)) = terminators.pop() {
            let TerminatorKind::Goto { target } = &mut terminator.kind else {
                unreachable!("a simple goto");
            };
            *changed |= *target != last;
            *target = last;
            if self.pred_count[current.index()] == 1 {
                // The last edge to `current` now goes to `last`.
                self.pred_count[current.index()] = 0;
            } else {
                self.pred_count[last.index()] += 1;
                self.pred_count[current.index()] -= 1;
            }
            self.basic_blocks[current.index()].terminator = Some(terminator);
        }
    }

    /// Merges the block `terminator` only goes to, if nothing else goes
    /// there, into the block being simplified: its statements will follow
    /// (`merged_blocks`), and its terminator replaces `terminator`.
    fn merge_successor(
        &mut self,
        merged_blocks: &mut Vec<BasicBlock>,
        terminator: &mut Terminator,
    ) -> bool {
        let target = match terminator.kind {
            TerminatorKind::Goto { target } if self.pred_count[target.index()] == 1 => target,
            _ => return false,
        };
        *terminator = match self.basic_blocks[target.index()].terminator.take() {
            Some(terminator) => terminator,
            // A loop nothing enters; it is not reachable.
            None => return false,
        };
        merged_blocks.push(target);
        self.pred_count[target.index()] = 0;
        true
    }
}

/// Removes the blocks nothing reaches, keeping the others in order, and
/// makes every empty (not cleanup) `unreachable` block the first one.
pub fn remove_dead_blocks(body: &mut Body) {
    let is_empty_unreachable = |data: &BasicBlockData| {
        data.statements.is_empty()
            && matches!(data.terminator().kind, TerminatorKind::Unreachable)
            && !data.is_cleanup
    };
    let reachable = body.reachable_blocks();
    let empty_unreachable = (body.basic_blocks.iter().enumerate())
        .filter(|&(block, data)| reachable[block] && is_empty_unreachable(data))
        .count();
    if reachable.iter().all(|&live| live) && empty_unreachable <= 1 {
        return;
    }
    let mut replacements: Vec<BasicBlock> = Vec::with_capacity(body.basic_blocks.len());
    let mut kept = Vec::new();
    let mut kept_unreachable = None;
    let mut deduplicated = false;
    for (block, data) in std::mem::take(&mut body.basic_blocks)
        .into_iter()
        .enumerate()
    {
        let new = BasicBlock(kept.len() as u32);
        if !reachable[block] {
            replacements.push(new);
            continue;
        }
        if is_empty_unreachable(&data) {
            let first = *kept_unreachable.get_or_insert(new);
            if first != new {
                replacements.push(first);
                deduplicated = true;
                continue;
            }
        }
        replacements.push(new);
        kept.push(data);
    }
    body.basic_blocks = kept;
    // The one `unreachable` block left comes from no single place.
    if deduplicated && let Some(block) = kept_unreachable {
        let terminator = body.basic_blocks[block.index()]
            .terminator
            .as_mut()
            .expect("every block is terminated");
        terminator.source_info = SourceInfo::outermost(TextRange::default());
    }
    for data in &mut body.basic_blocks {
        let terminator = data.terminator.as_mut().expect("every block is terminated");
        terminator
            .kind
            .successors_mut(|target| *target = replacements[target.index()]);
    }
}
