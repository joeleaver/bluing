//! The stackifier: wasm's structured control flow (`block`, `loop`, `if`
//! and branches to enclosing labels) from a function's control-flow
//! graph, by Ramsey's "Beyond Relooper: recursive translation of
//! unstructured control flow to structured control flow" (ICFP 2022).
//!
//! The dominator tree is translated from the start block down. A block
//! that is the target of a back edge is a loop header: its code is in a
//! `loop`, which the back edges branch to. A block with two or more
//! forward predecessors is a merge node: it follows a `block` placed in
//! its immediate dominator's code, which its predecessors branch out of.
//! Any other block is the target of exactly one forward edge, from its
//! immediate dominator, and its code is placed where that edge is taken.
//! A block's merge children follow nested `block`s around its code, the
//! one latest in reverse postorder outermost, so that every forward edge
//! leaves an enclosing `block`.
//!
//! The result is a sequence of [`Item`]s, saying where each block's code
//! goes and the depth of the label each edge branches to; lowering
//! (step 4) fills in the instructions. The translation keeps its own
//! stack of work rather than recursing on the dominator tree, which is as
//! deep as the longest chain of blocks.

mod cfg;

use std::fmt;

use bluing_mir::graph::ControlFlowGraph;
use bluing_mir::graph::dominators::dominators;
use bluing_mir::mir::{BasicBlock, START_BLOCK};

pub use cfg::{Cfg, Exit};

/// A step of structured control flow, as wasm writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// `block`: a branch to it goes past its `End`.
    Block,
    /// `loop`: a branch to it goes back to its start.
    Loop,
    /// `if` on the two-way switch of the code before it: the then arm is
    /// the target of its one value, the else arm its otherwise.
    If,
    Else,
    End,
    /// A block's code: its statements, and its terminator up to where it
    /// goes. What follows is where: an [`Item::Br`], an [`Item::If`] or
    /// [`Item::Table`], or, if it goes to one block, that block's code.
    Code(BasicBlock),
    /// A branch to the enclosing label this many out (0 is the
    /// innermost).
    Br(u32),
    /// The switch of the code before it, as branches: the depth of the
    /// label for each of its values, in order, and for its otherwise.
    Table {
        values: Vec<u32>,
        otherwise: u32,
    },
}

/// A function's structured control flow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Structured {
    pub items: Vec<Item>,
}

/// The structured control flow of `cfg`, which must be reducible: MIR
/// built from Rust is, so an irreducible graph is a compiler bug.
pub fn stackify(cfg: &Cfg) -> Structured {
    let mut stackifier = Stackifier::new(cfg);
    let mut work = vec![Work::Tree(START_BLOCK)];
    while let Some(next) = work.pop() {
        stackifier.step(next, &mut work);
    }
    assert!(stackifier.labels.is_empty());
    Structured {
        items: stackifier.items,
    }
}

/// What is left to translate, on a stack: the next is last.
enum Work {
    /// A block's code, in the structure it heads, with its dominator-tree
    /// children's.
    Tree(BasicBlock),
    /// A block's code and where it goes.
    Code(BasicBlock),
    /// The edge between two blocks.
    Branch {
        from: BasicBlock,
        to: BasicBlock,
    },
    Open(Label),
    Else,
    /// The end of the innermost label.
    Close,
}

/// What a branch to an enclosing label goes to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Label {
    /// A `block` the code of this block follows.
    Block(BasicBlock),
    /// The `loop` this block heads.
    Loop(BasicBlock),
    If,
}

/// How a block's code leaves it.
enum Shape {
    Leave,
    /// To one block.
    Jump(BasicBlock),
    /// To one block for a switch's one value, else to another.
    If {
        then: BasicBlock,
        else_: BasicBlock,
    },
    /// To three blocks or more, or two for several values: every target
    /// is a label.
    Table,
}

struct Stackifier<'a> {
    cfg: &'a Cfg,
    /// Each block's number in reverse postorder (`u32::MAX` for those that
    /// do not run).
    rpo_number: Vec<u32>,
    is_loop_header: Vec<bool>,
    is_merge_node: Vec<bool>,
    /// Each block's children in the dominator tree, in reverse postorder.
    children: Vec<Vec<BasicBlock>>,
    labels: Vec<Label>,
    items: Vec<Item>,
}

impl<'a> Stackifier<'a> {
    fn new(cfg: &'a Cfg) -> Stackifier<'a> {
        let blocks = cfg.reverse_postorder();
        let len = cfg.num_nodes();
        let mut rpo_number = vec![u32::MAX; len];
        for (number, block) in blocks.iter().enumerate() {
            rpo_number[block.index()] = number as u32;
        }
        let dominators = dominators(cfg);
        let mut is_loop_header = vec![false; len];
        let mut forward_predecessors = vec![0u32; len];
        for &block in &blocks {
            for target in distinct_targets(cfg.exit(block)) {
                if rpo_number[target.index()] <= rpo_number[block.index()] {
                    assert!(
                        dominators.dominates(target, block),
                        "control flow from {block:?} to {target:?} is irreducible"
                    );
                    is_loop_header[target.index()] = true;
                } else {
                    forward_predecessors[target.index()] += 1;
                }
            }
        }
        let mut children = vec![Vec::new(); len];
        for &block in &blocks {
            if let Some(parent) = dominators.immediate_dominator(block) {
                children[parent.index()].push(block);
            }
        }
        Stackifier {
            cfg,
            rpo_number,
            is_loop_header,
            is_merge_node: forward_predecessors.iter().map(|&n| n >= 2).collect(),
            children,
            labels: Vec::new(),
            items: Vec::new(),
        }
    }

    fn step(&mut self, next: Work, work: &mut Vec<Work>) {
        match next {
            Work::Tree(block) => {
                // The children that follow `block`s around its code: its
                // merge children, or for a table all of them, since a
                // table's every target is a label (a child that is not a
                // merge node has one forward predecessor, its parent, so
                // it is one of the table's targets).
                let table = matches!(self.shape(block), Shape::Table);
                let mut followers: Vec<BasicBlock> = (self.children[block.index()].iter())
                    .copied()
                    .filter(|&child| table || self.is_merge_node[child.index()])
                    .collect();
                followers.reverse();
                // What to do, in order, pushed last first.
                let mut steps = Vec::new();
                let is_loop_header = self.is_loop_header[block.index()];
                if is_loop_header {
                    steps.push(Work::Open(Label::Loop(block)));
                }
                steps.extend(followers.iter().map(|&f| Work::Open(Label::Block(f))));
                steps.push(Work::Code(block));
                for &follower in followers.iter().rev() {
                    steps.extend([Work::Close, Work::Tree(follower)]);
                }
                if is_loop_header {
                    steps.push(Work::Close);
                }
                work.extend(steps.into_iter().rev());
            }
            Work::Code(block) => {
                self.items.push(Item::Code(block));
                match self.shape(block) {
                    Shape::Leave => {}
                    Shape::Jump(to) => work.push(Work::Branch { from: block, to }),
                    Shape::If { then, else_ } => work.extend([
                        Work::Close,
                        Work::Branch {
                            from: block,
                            to: else_,
                        },
                        Work::Else,
                        Work::Branch {
                            from: block,
                            to: then,
                        },
                        Work::Open(Label::If),
                    ]),
                    Shape::Table => {
                        let Exit::Switch { values, otherwise } = self.cfg.exit(block) else {
                            unreachable!("only a switch is a table");
                        };
                        let values = (values.iter())
                            .map(|&to| self.label_depth(block, to))
                            .collect();
                        let otherwise = self.label_depth(block, *otherwise);
                        self.items.push(Item::Table { values, otherwise });
                    }
                }
            }
            Work::Branch { from, to } => {
                if self.is_backward(from, to) || self.is_merge_node[to.index()] {
                    let depth = self.label_depth(from, to);
                    self.items.push(Item::Br(depth));
                } else {
                    work.push(Work::Tree(to));
                }
            }
            Work::Open(label) => {
                self.items.push(match label {
                    Label::Block(_) => Item::Block,
                    Label::Loop(_) => Item::Loop,
                    Label::If => Item::If,
                });
                self.labels.push(label);
            }
            Work::Else => self.items.push(Item::Else),
            Work::Close => {
                self.labels.pop().expect("a label is open");
                self.items.push(Item::End);
            }
        }
    }

    fn shape(&self, block: BasicBlock) -> Shape {
        let exit = self.cfg.exit(block);
        let targets = distinct_targets(exit);
        match (exit, targets.as_slice()) {
            (_, []) => Shape::Leave,
            (_, &[to]) => Shape::Jump(to),
            (Exit::Switch { values, otherwise }, _) if values.len() == 1 => Shape::If {
                then: values[0],
                else_: *otherwise,
            },
            _ => Shape::Table,
        }
    }

    fn is_backward(&self, from: BasicBlock, to: BasicBlock) -> bool {
        self.rpo_number[to.index()] <= self.rpo_number[from.index()]
    }

    /// The depth of the label the edge from `from` to `to` branches to: the
    /// `loop` `to` heads for a back edge, else the `block` `to` follows.
    fn label_depth(&self, from: BasicBlock, to: BasicBlock) -> u32 {
        let label = if self.is_backward(from, to) {
            Label::Loop(to)
        } else {
            Label::Block(to)
        };
        let position = (self.labels.iter())
            .rposition(|&open| open == label)
            .unwrap_or_else(|| panic!("the edge from {from:?} to {to:?} has a label"));
        (self.labels.len() - 1 - position) as u32
    }
}

/// Where `exit` goes, each block once, in order.
fn distinct_targets(exit: &Exit) -> Vec<BasicBlock> {
    let mut targets: Vec<BasicBlock> = Vec::new();
    for target in exit.targets() {
        if !targets.contains(&target) {
            targets.push(target);
        }
    }
    targets
}

/// As wasm's text format writes it, a line each, nested by indentation.
impl fmt::Display for Structured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut depth = 0usize;
        for item in &self.items {
            if matches!(item, Item::Else | Item::End) {
                depth -= 1;
            }
            write!(f, "{:1$}", "", depth * 2)?;
            match item {
                Item::Block => writeln!(f, "block")?,
                Item::Loop => writeln!(f, "loop")?,
                Item::If => writeln!(f, "if")?,
                Item::Else => writeln!(f, "else")?,
                Item::End => writeln!(f, "end")?,
                Item::Code(block) => writeln!(f, "bb{}", block.0)?,
                Item::Br(depth) => writeln!(f, "br {depth}")?,
                Item::Table { values, otherwise } => {
                    write!(f, "br_table")?;
                    for depth in values {
                        write!(f, " {depth}")?;
                    }
                    writeln!(f, " {otherwise}")?;
                }
            }
            if matches!(item, Item::Block | Item::Loop | Item::If | Item::Else) {
                depth += 1;
            }
        }
        Ok(())
    }
}
