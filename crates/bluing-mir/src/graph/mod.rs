//! Control-flow graphs over basic blocks and the algorithms on them, as
//! rustc's `rustc_data_structures::graph`: a graph is anything with a
//! start, successors and predecessors, so that an analysis can run on a
//! body or on the part of it that runs once monomorphized.

pub mod dominators;

use crate::mir::BasicBlock;

/// A control-flow graph whose nodes are basic blocks (rustc's
/// `ControlFlowGraph`).
pub trait ControlFlowGraph {
    /// How many nodes there are: every node's index is below it.
    fn num_nodes(&self) -> usize;
    fn start_node(&self) -> BasicBlock;
    fn successors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock>;
    fn predecessors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock>;
}

#[cfg(test)]
mod tests;
