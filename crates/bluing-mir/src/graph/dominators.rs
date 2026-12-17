//! Finding the dominators in a control-flow graph: rustc's
//! `rustc_data_structures/src/graph/dominators/mod.rs`, the simple
//! Lengauer-Tarjan algorithm as Georgiadis describes it ("Linear-Time
//! Algorithms for Dominators and Related Problems"), with dominance
//! answered from the dominator tree's depth-first visiting times.

use super::ControlFlowGraph;
use crate::mir::BasicBlock;

/// A node's index in the depth-first preorder from the start.
type PreorderIndex = usize;

/// Each reachable node's immediate dominator, and dominance between them.
#[derive(Clone, Debug)]
pub struct Dominators {
    kind: Kind,
}

#[derive(Clone, Debug)]
enum Kind {
    /// A path of one or two nodes from node 0, the common case for small
    /// bodies: each node is dominated by those before it.
    Path,
    General(Inner),
}

pub fn dominators<G: ControlFlowGraph>(graph: &G) -> Dominators {
    if is_small_path_graph(graph) {
        Dominators { kind: Kind::Path }
    } else {
        Dominators {
            kind: Kind::General(dominators_impl(graph)),
        }
    }
}

fn is_small_path_graph<G: ControlFlowGraph>(graph: &G) -> bool {
    if graph.start_node().index() != 0 {
        return false;
    }
    if graph.num_nodes() == 1 {
        return true;
    }
    if graph.num_nodes() == 2 {
        return graph
            .successors(graph.start_node())
            .any(|node| node.index() == 1);
    }
    false
}

fn dominators_impl<G: ControlFlowGraph>(graph: &G) -> Inner {
    // The preorder (to it and back), and each node's parent in the
    // depth-first tree, from one traversal.
    let mut parent: Vec<PreorderIndex> = Vec::with_capacity(graph.num_nodes());
    let mut pre_order_to_real: Vec<BasicBlock> = Vec::with_capacity(graph.num_nodes());
    let mut real_to_pre_order: Vec<Option<PreorderIndex>> = vec![None; graph.num_nodes()];
    pre_order_to_real.push(graph.start_node());
    // The parent of the root is the root for now.
    parent.push(0);
    real_to_pre_order[graph.start_node().index()] = Some(0);
    let mut stack = vec![(0, graph.successors(graph.start_node()))];
    'recurse: while let Some((pre_order_idx, iter)) = stack.last_mut() {
        let pre_order_idx = *pre_order_idx;
        for successor in iter.by_ref() {
            if real_to_pre_order[successor.index()].is_none() {
                let index = pre_order_to_real.len();
                pre_order_to_real.push(successor);
                real_to_pre_order[successor.index()] = Some(index);
                parent.push(pre_order_idx);
                stack.push((index, graph.successors(successor)));
                continue 'recurse;
            }
        }
        stack.pop();
    }

    let reachable_vertices = pre_order_to_real.len();
    let mut idom: Vec<PreorderIndex> = vec![0; reachable_vertices];
    let mut semi: Vec<PreorderIndex> = (0..reachable_vertices).collect();
    let mut label = semi.clone();
    let mut bucket: Vec<Vec<PreorderIndex>> = vec![Vec::new(); reachable_vertices];
    let mut lastlinked = None;

    // The vertices in reverse preorder, as the simple Lengauer-Tarjan
    // algorithm visits them. For each vertex `w` but the root, `semi[w]`
    // is a proper ancestor of `w` (its semidominator: the vertex of least
    // preorder number with a path to `w` through vertices numbered above
    // `w` only), and `idom[w]` an ancestor of `semi[w]`.
    for w in (1..reachable_vertices).rev() {
        // The vertices whose semidominator is `w`, all numbered above it
        // and so already seen: their immediate dominators (Lemma 5 of the
        // 1979 paper) are `w`, or that of the vertex `eval` finds, which
        // the pass below settles.
        for &v in &bucket[w] {
            let y = eval(&mut parent, lastlinked, &semi, &mut label, v);
            idom[v] = if semi[y] < w { y } else { w };
        }

        // `semi[w]` (Lemma 4): the least of its predecessors numbered
        // below it and the semidominators `eval` finds above them.
        semi[w] = w;
        for v in graph.predecessors(pre_order_to_real[w]) {
            // A reachable vertex may have unreachable predecessors.
            let Some(v) = real_to_pre_order[v.index()] else {
                continue;
            };
            let x = eval(&mut parent, lastlinked, &semi, &mut label, v);
            semi[w] = std::cmp::min(semi[w], semi[x]);
        }

        // When the parent is the semidominator, it is the immediate
        // dominator; otherwise that is found from the bucket.
        let z = parent[w];
        if z != semi[w] {
            bucket[semi[w]].push(w);
        } else {
            idom[w] = z;
        }

        // `parent` holds the forest's ancestors for the vertices processed,
        // from `lastlinked` on.
        lastlinked = Some(w);
    }

    // Where `idom[w]` is a relative dominator (an ancestor with the same
    // immediate dominator), take that one's.
    for w in 1..reachable_vertices {
        if idom[w] != semi[w] {
            idom[w] = idom[idom[w]];
        }
    }

    let mut immediate_dominators = vec![None; graph.num_nodes()];
    for (index, node) in pre_order_to_real.iter().enumerate() {
        immediate_dominators[node.index()] = Some(pre_order_to_real[idom[index]]);
    }
    let start_node = graph.start_node();
    immediate_dominators[start_node.index()] = None;
    let time = compute_access_time(start_node, &immediate_dominators);
    Inner {
        immediate_dominators,
        time,
    }
}

/// Evaluates the link-eval forest: the vertex of least semidominator on
/// the path from `node`'s root in the forest (exclusive) to `node`.
fn eval(
    ancestor: &mut [PreorderIndex],
    lastlinked: Option<PreorderIndex>,
    semi: &[PreorderIndex],
    label: &mut [PreorderIndex],
    node: PreorderIndex,
) -> PreorderIndex {
    if is_processed(node, lastlinked) {
        compress(ancestor, lastlinked, semi, label, node);
        label[node]
    } else {
        node
    }
}

fn is_processed(v: PreorderIndex, lastlinked: Option<PreorderIndex>) -> bool {
    lastlinked.is_some_and(|last| v >= last)
}

fn compress(
    ancestor: &mut [PreorderIndex],
    lastlinked: Option<PreorderIndex>,
    semi: &[PreorderIndex],
    label: &mut [PreorderIndex],
    v: PreorderIndex,
) {
    assert!(is_processed(v, lastlinked));
    // The processed ancestors, on a stack of our own rather than by
    // recursing, which could run out of stack.
    let mut stack = vec![v];
    let mut u = ancestor[v];
    while is_processed(u, lastlinked) {
        stack.push(u);
        u = ancestor[u];
    }
    for pair in stack.windows(2).rev() {
        let (v, u) = (pair[0], pair[1]);
        if semi[label[u]] < semi[label[v]] {
            label[v] = label[u];
        }
        ancestor[v] = ancestor[u];
    }
}

#[derive(Clone, Debug)]
struct Inner {
    /// Each node's immediate dominator: following them gives all its
    /// dominators.
    immediate_dominators: Vec<Option<BasicBlock>>,
    time: Vec<Time>,
}

impl Dominators {
    /// Whether `node` can be reached from the start.
    pub fn is_reachable(&self, node: BasicBlock) -> bool {
        match &self.kind {
            Kind::Path => true,
            Kind::General(g) => g.time[node.index()].start != 0,
        }
    }

    /// The immediate dominator of `node`, but for the start.
    pub fn immediate_dominator(&self, node: BasicBlock) -> Option<BasicBlock> {
        match &self.kind {
            Kind::Path => node.0.checked_sub(1).map(BasicBlock),
            Kind::General(g) => g.immediate_dominators[node.index()],
        }
    }

    /// Whether `a` dominates `b`, which must be reachable.
    pub fn dominates(&self, a: BasicBlock, b: BasicBlock) -> bool {
        match &self.kind {
            Kind::Path => a.index() <= b.index(),
            Kind::General(g) => {
                let a = g.time[a.index()];
                let b = g.time[b.index()];
                assert!(b.start != 0, "the node is reachable");
                a.start <= b.start && b.finish <= a.finish
            }
        }
    }

    /// Whether `a` dominates `b`, which must be reachable, and is not `b`.
    pub fn strictly_dominates(&self, a: BasicBlock, b: BasicBlock) -> bool {
        match &self.kind {
            Kind::Path => a.index() < b.index(),
            Kind::General(g) => {
                let a = g.time[a.index()];
                let b = g.time[b.index()];
                assert!(b.start != 0, "the node is reachable");
                a.start < b.start && b.finish < a.finish
            }
        }
    }
}

/// How many vertices of the dominator tree had been discovered when a
/// depth-first search of it started and finished a vertex: both zero for
/// one not reachable.
#[derive(Clone, Copy, Default, Debug)]
struct Time {
    start: u32,
    finish: u32,
}

fn compute_access_time(
    start_node: BasicBlock,
    immediate_dominators: &[Option<BasicBlock>],
) -> Vec<Time> {
    // The dominator tree's edges transposed: the children of `v` are
    // `node[edges[v].start..edges[v].end]`.
    let mut edges: Vec<std::ops::Range<u32>> = vec![0..0; immediate_dominators.len()];
    for idom in immediate_dominators.iter().flatten() {
        edges[idom.index()].end += 1;
    }
    let mut m = 0;
    for edge in &mut edges {
        m += edge.end;
        edge.start = m;
        edge.end = m;
    }
    let mut node = vec![BasicBlock(0); m as usize];
    for (i, idom) in immediate_dominators.iter().enumerate() {
        if let Some(idom) = idom {
            edges[idom.index()].start -= 1;
            node[edges[idom.index()].start as usize] = BasicBlock(i as u32);
        }
    }

    // A depth-first search of the dominator tree.
    let mut time = vec![Time::default(); immediate_dominators.len()];
    let mut stack = Vec::new();
    let mut discovered = 1;
    stack.push(start_node);
    time[start_node.index()].start = discovered;
    while let Some(&i) = stack.last() {
        let edge = &mut edges[i.index()];
        if edge.start == edge.end {
            time[i.index()].finish = discovered;
            stack.pop();
        } else {
            let j = node[edge.start as usize];
            edge.start += 1;
            discovered += 1;
            time[j.index()].start = discovered;
            stack.push(j);
        }
    }
    time
}
