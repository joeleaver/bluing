//! A function's control flow as code generation sees it: where each block
//! that runs goes once the function is monomorphized, without the edges
//! that are never taken (unwinding: a panic aborts).

use bluing_mir::graph::ControlFlowGraph;
use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::{BasicBlock, Body, START_BLOCK, TerminatorKind};
use bluing_mir::mono::{const_switch, mono_reachable};
use bluing_ty::ty::Substs;

/// Where a block goes after its code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exit {
    /// Out of the function: it returns, or traps (`unreachable`, a call
    /// that does not return).
    Leave,
    /// To one block.
    Goto(BasicBlock),
    /// A `switchInt`: to the target of each of its values, in order, or
    /// else to `otherwise`.
    Switch {
        values: Vec<BasicBlock>,
        otherwise: BasicBlock,
    },
}

impl Exit {
    /// The blocks it may go to, in order, with repeats.
    pub fn targets(&self) -> impl Iterator<Item = BasicBlock> + '_ {
        let (values, last): (&[BasicBlock], Option<BasicBlock>) = match self {
            Exit::Leave => (&[], None),
            Exit::Goto(target) => (&[], Some(*target)),
            Exit::Switch { values, otherwise } => (values, Some(*otherwise)),
        };
        values.iter().copied().chain(last)
    }

    /// Where a runtime MIR terminator goes.
    fn of_terminator(kind: &TerminatorKind) -> Exit {
        match kind {
            TerminatorKind::Goto { target }
            | TerminatorKind::Assert { target, .. }
            | TerminatorKind::Drop { target, .. } => Exit::Goto(*target),
            TerminatorKind::Call { target, .. } => target.map_or(Exit::Leave, Exit::Goto),
            TerminatorKind::SwitchInt { targets, .. } => Exit::Switch {
                values: targets.values.iter().map(|&(_, target)| target).collect(),
                otherwise: targets.otherwise,
            },
            TerminatorKind::Return | TerminatorKind::Unreachable => Exit::Leave,
            TerminatorKind::UnwindResume
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {
                panic!("runtime MIR under `panic=abort` has no `{kind:?}`")
            }
        }
    }
}

/// The control-flow graph of a function, from its start block (`bb0`).
#[derive(Clone, Debug)]
pub struct Cfg {
    /// Where each block goes, for the blocks that run; `None` for the
    /// others.
    exits: Vec<Option<Exit>>,
    predecessors: Vec<Vec<BasicBlock>>,
}

impl Cfg {
    /// The graph of these blocks, of which `bb0` and every block one goes
    /// to must run.
    pub fn new(exits: Vec<Option<Exit>>) -> Cfg {
        assert!(exits.first().is_some_and(Option::is_some), "bb0 runs");
        let mut predecessors = vec![Vec::new(); exits.len()];
        for (index, exit) in exits.iter().enumerate() {
            for target in exit.iter().flat_map(Exit::targets) {
                assert!(
                    exits.get(target.index()).is_some_and(Option::is_some),
                    "bb{index} goes to {target:?}, which runs"
                );
                predecessors[target.index()].push(BasicBlock(index as u32));
            }
        }
        Cfg {
            exits,
            predecessors,
        }
    }

    /// The graph of `body`'s runtime MIR instantiated with `substs`: the
    /// blocks that run, and a `switchInt` on what is then a constant as a
    /// `goto` to its target, as rustc's code generation branches.
    pub fn of_body(ev: &mut Evaluator<'_, '_>, body: &Body, substs: Substs) -> Cfg {
        let mut exits = vec![None; body.basic_blocks.len()];
        for block in mono_reachable(ev, body, substs) {
            let exit = match const_switch(ev, body, block, substs) {
                Some(target) => Exit::Goto(target),
                None => Exit::of_terminator(&body.block(block).terminator().kind),
            };
            exits[block.index()] = Some(exit);
        }
        Cfg::new(exits)
    }

    /// Where `block`, which must run, goes.
    pub fn exit(&self, block: BasicBlock) -> &Exit {
        self.exits[block.index()].as_ref().expect("the block runs")
    }

    /// The blocks that run, in reverse postorder (as
    /// `Body::reverse_postorder`: a depth-first search that follows each
    /// block's last successor first).
    pub fn reverse_postorder(&self) -> Vec<BasicBlock> {
        let mut visited = vec![false; self.exits.len()];
        let mut stack: Vec<(BasicBlock, Vec<BasicBlock>)> = Vec::new();
        let mut order = Vec::new();
        let mut visit = |block: BasicBlock, stack: &mut Vec<(BasicBlock, Vec<BasicBlock>)>| {
            if !std::mem::replace(&mut visited[block.index()], true) {
                stack.push((block, self.exit(block).targets().collect()));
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
}

impl ControlFlowGraph for Cfg {
    fn num_nodes(&self) -> usize {
        self.exits.len()
    }

    fn start_node(&self) -> BasicBlock {
        START_BLOCK
    }

    fn successors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        self.exits[node.index()].iter().flat_map(Exit::targets)
    }

    fn predecessors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        self.predecessors[node.index()].iter().copied()
    }
}
