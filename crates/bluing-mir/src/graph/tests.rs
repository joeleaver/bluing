//! rustc's tests of its dominators (`graph/dominators/tests.rs`), on a
//! graph given by its edges.

use super::ControlFlowGraph;
use super::dominators::dominators;
use crate::mir::BasicBlock;

struct TestGraph {
    num_nodes: usize,
    start_node: usize,
    edges: Vec<(usize, usize)>,
}

impl TestGraph {
    fn new(start_node: usize, edges: &[(usize, usize)]) -> TestGraph {
        let num_nodes = edges
            .iter()
            .map(|&(a, b)| a.max(b) + 1)
            .chain([start_node + 1])
            .max()
            .unwrap_or(0);
        TestGraph {
            num_nodes,
            start_node,
            edges: edges.to_vec(),
        }
    }
}

impl ControlFlowGraph for TestGraph {
    fn num_nodes(&self) -> usize {
        self.num_nodes
    }

    fn start_node(&self) -> BasicBlock {
        BasicBlock(self.start_node as u32)
    }

    fn successors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        (self.edges.iter())
            .filter(move |&&(a, _)| a == node.index())
            .map(|&(_, b)| BasicBlock(b as u32))
    }

    fn predecessors(&self, node: BasicBlock) -> impl Iterator<Item = BasicBlock> {
        (self.edges.iter())
            .filter(move |&&(_, b)| b == node.index())
            .map(|&(a, _)| BasicBlock(a as u32))
    }
}

fn bb(index: u32) -> BasicBlock {
    BasicBlock(index)
}

#[test]
fn diamond() {
    let graph = TestGraph::new(0, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
    let d = dominators(&graph);
    assert_eq!(d.immediate_dominator(bb(0)), None);
    assert_eq!(d.immediate_dominator(bb(1)), Some(bb(0)));
    assert_eq!(d.immediate_dominator(bb(2)), Some(bb(0)));
    assert_eq!(d.immediate_dominator(bb(3)), Some(bb(0)));
}

#[test]
fn paper() {
    // The example from the paper.
    let graph = TestGraph::new(
        6,
        &[
            (6, 5),
            (6, 4),
            (5, 1),
            (4, 2),
            (4, 3),
            (1, 2),
            (2, 3),
            (3, 2),
            (2, 1),
        ],
    );
    let d = dominators(&graph);
    // 0 is not in the graph.
    assert_eq!(d.immediate_dominator(bb(0)), None);
    assert_eq!(d.immediate_dominator(bb(1)), Some(bb(6)));
    assert_eq!(d.immediate_dominator(bb(2)), Some(bb(6)));
    assert_eq!(d.immediate_dominator(bb(3)), Some(bb(6)));
    assert_eq!(d.immediate_dominator(bb(4)), Some(bb(6)));
    assert_eq!(d.immediate_dominator(bb(5)), Some(bb(6)));
    assert_eq!(d.immediate_dominator(bb(6)), None);
}

#[test]
fn paper_slt() {
    // The example from the paper.
    let graph = TestGraph::new(
        1,
        &[
            (1, 2),
            (1, 3),
            (2, 3),
            (2, 7),
            (3, 4),
            (3, 6),
            (4, 5),
            (5, 4),
            (6, 7),
            (7, 8),
            (8, 5),
        ],
    );
    dominators(&graph);
}

#[test]
fn immediate_dominator() {
    let graph = TestGraph::new(1, &[(1, 2), (2, 3)]);
    let d = dominators(&graph);
    assert_eq!(d.immediate_dominator(bb(0)), None);
    assert_eq!(d.immediate_dominator(bb(1)), None);
    assert_eq!(d.immediate_dominator(bb(2)), Some(bb(1)));
    assert_eq!(d.immediate_dominator(bb(3)), Some(bb(2)));
}

#[test]
fn transitive_dominator() {
    let graph = TestGraph::new(
        0,
        &[
            // The first branch of the tree.
            (0, 1),
            (1, 2),
            (2, 3),
            (3, 4),
            // The second.
            (1, 5),
            (5, 6),
            // The third.
            (0, 7),
            // These make 0 the dominator of 2 and 3.
            (7, 2),
            (5, 3),
        ],
    );
    let d = dominators(&graph);
    assert_eq!(d.immediate_dominator(bb(2)), Some(bb(0)));
    // This used to return Some(1).
    assert_eq!(d.immediate_dominator(bb(3)), Some(bb(0)));
}
