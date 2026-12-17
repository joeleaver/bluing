//! Strongly connected components of a directed graph (rustc's
//! `rustc_data_structures::graph::scc`, without its annotations): each
//! node's component, numbered so that a component's successors come
//! before it, and the edges between components.

/// The components of a graph of `num_nodes` nodes.
#[derive(Clone, Debug)]
pub struct Sccs {
    scc_of: Vec<u32>,
    /// Each component's successors, deduplicated, in the order found.
    successors: Vec<Vec<u32>>,
}

impl Sccs {
    /// Computes the components of the graph whose edges from each node
    /// are `successors(node)`, walking the nodes in order (as rustc's
    /// `SccsConstruction`, depth first from each unvisited node).
    pub fn new(num_nodes: usize, successors: &dyn Fn(usize) -> Vec<usize>) -> Sccs {
        const UNVISITED: u32 = u32::MAX;
        let mut index = vec![UNVISITED; num_nodes];
        let mut lowlink = vec![0u32; num_nodes];
        let mut on_stack = vec![false; num_nodes];
        let mut stack: Vec<usize> = Vec::new();
        let mut scc_of = vec![UNVISITED; num_nodes];
        let mut scc_count = 0u32;
        let mut next_index = 0u32;
        // An explicit stack of (node, its successors, the next to visit).
        let mut work: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        for root in 0..num_nodes {
            if index[root] != UNVISITED {
                continue;
            }
            index[root] = next_index;
            lowlink[root] = next_index;
            next_index += 1;
            stack.push(root);
            on_stack[root] = true;
            work.push((root, successors(root), 0));
            while let Some((node, succs, next)) = work.last_mut() {
                let node = *node;
                if let Some(&succ) = succs.get(*next) {
                    *next += 1;
                    if index[succ] == UNVISITED {
                        index[succ] = next_index;
                        lowlink[succ] = next_index;
                        next_index += 1;
                        stack.push(succ);
                        on_stack[succ] = true;
                        work.push((succ, successors(succ), 0));
                    } else if on_stack[succ] {
                        lowlink[node] = lowlink[node].min(index[succ]);
                    }
                    continue;
                }
                work.pop();
                if let Some((parent, ..)) = work.last() {
                    let parent = *parent;
                    lowlink[parent] = lowlink[parent].min(lowlink[node]);
                }
                if lowlink[node] == index[node] {
                    loop {
                        let member = stack.pop().expect("the component's nodes are stacked");
                        on_stack[member] = false;
                        scc_of[member] = scc_count;
                        if member == node {
                            break;
                        }
                    }
                    scc_count += 1;
                }
            }
        }
        let mut scc_successors = vec![Vec::new(); scc_count as usize];
        for node in 0..num_nodes {
            let from = scc_of[node];
            for succ in successors(node) {
                let to = scc_of[succ];
                if to != from && !scc_successors[from as usize].contains(&to) {
                    scc_successors[from as usize].push(to);
                }
            }
        }
        Sccs {
            scc_of,
            successors: scc_successors,
        }
    }

    pub fn num_sccs(&self) -> usize {
        self.successors.len()
    }

    /// The component of `node`.
    pub fn scc(&self, node: usize) -> usize {
        self.scc_of[node] as usize
    }

    /// The components directly reachable from `scc`, which come before it.
    pub fn successors(&self, scc: usize) -> impl Iterator<Item = usize> + '_ {
        self.successors[scc].iter().map(|&s| s as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::Sccs;

    #[test]
    fn components_come_after_their_successors() {
        // 0 -> 1 <-> 2 -> 3, 4 alone.
        let edges = [(0, 1), (1, 2), (2, 1), (2, 3)];
        let succ = |n: usize| edges.iter().filter(|e| e.0 == n).map(|e| e.1).collect();
        let sccs = Sccs::new(5, &succ);
        assert_eq!(sccs.num_sccs(), 4);
        assert_eq!(sccs.scc(1), sccs.scc(2));
        assert!(sccs.scc(3) < sccs.scc(1) && sccs.scc(1) < sccs.scc(0));
        let from_cycle: Vec<usize> = sccs.successors(sccs.scc(1)).collect();
        assert_eq!(from_cycle, [sccs.scc(3)]);
        assert_eq!(sccs.successors(sccs.scc(4)).count(), 0);
    }
}
