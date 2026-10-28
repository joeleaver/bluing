//! Checks a function's structured control flow against its graph.

use std::collections::BTreeMap;

use bluing_codegen::abi::WasmSig;
use bluing_codegen::stackify::{Cfg, Exit, Item, Structured};
use bluing_codegen::wasm::instr::{BlockType, Instr};
use bluing_codegen::wasm::module::{Function, Module};
use bluing_mir::mir::BasicBlock;

/// Checks that `structured` runs as `cfg` does: each block that runs has
/// its code once, and control leaves it for each of its targets as its
/// shape says, by a branch to an enclosing label (out of a `block` for a
/// forward edge, back to a `loop` for a backward one) that lands on the
/// target's code, or by going on into it. Then checks it validates as
/// wasm with placeholder code.
pub fn check(cfg: &Cfg, structured: &Structured) {
    let items = &structured.items;
    let mut rpo_number = BTreeMap::new();
    for (number, block) in cfg.reverse_postorder().into_iter().enumerate() {
        rpo_number.insert(block, number);
    }
    // Each opening's `else` and `end`, and the labels open at each item.
    let mut elses = BTreeMap::new();
    let mut ends = BTreeMap::new();
    let mut labels_at = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    let mut code_at = BTreeMap::new();
    for (index, item) in items.iter().enumerate() {
        match item {
            Item::Else => {
                let &opening = open.last().expect("`else` in an `if`");
                assert_eq!(items[opening], Item::If, "`else` in an `if`");
                assert!(elses.insert(opening, index).is_none(), "one `else`");
            }
            Item::End => {
                let opening = open.pop().expect("`end` closes a label");
                ends.insert(opening, index);
            }
            Item::Code(block) => {
                assert!(code_at.insert(*block, index).is_none(), "{block:?} once");
            }
            _ => {}
        }
        labels_at.push(open.clone());
        if matches!(item, Item::Block | Item::Loop | Item::If) {
            open.push(index);
        }
    }
    assert!(open.is_empty(), "every label is closed");
    assert!(
        code_at.keys().eq(rpo_number.keys()),
        "every block that runs has code"
    );
    // Where control is at `index`: the code it gets to past openings.
    let landing = |mut index: usize| {
        while matches!(items.get(index), Some(Item::Block | Item::Loop)) {
            index += 1;
        }
        match items.get(index) {
            Some(Item::Code(block)) => Some(*block),
            _ => None,
        }
    };
    let branch = |at: usize, depth: u32, from: BasicBlock, to: BasicBlock| {
        let labels = &labels_at[at];
        let opening = labels[labels.len() - 1 - depth as usize];
        let backward = rpo_number[&to] <= rpo_number[&from];
        let lands = match items[opening] {
            Item::Loop => {
                assert!(
                    backward,
                    "{from:?} to {to:?}: only back edges go to a `loop`"
                );
                landing(opening + 1)
            }
            Item::Block => {
                assert!(!backward, "{from:?} to {to:?}: back edges go to a `loop`");
                landing(ends[&opening] + 1)
            }
            _ => panic!("{from:?} to {to:?}: no branch goes to an `if`"),
        };
        assert_eq!(lands, Some(to), "{from:?} branches to {to:?}");
    };
    let reaches = |at: usize, from: BasicBlock, to: BasicBlock| match items.get(at) {
        Some(Item::Br(depth)) => branch(at, *depth, from, to),
        _ => assert_eq!(landing(at), Some(to), "{from:?} goes on into {to:?}"),
    };
    for (&block, &at) in &code_at {
        let exit = cfg.exit(block);
        let mut targets: Vec<BasicBlock> = Vec::new();
        for target in exit.targets() {
            if !targets.contains(&target) {
                targets.push(target);
            }
        }
        let next = at + 1;
        match (exit, targets.as_slice()) {
            (_, []) => assert!(
                matches!(items.get(next), None | Some(Item::Else | Item::End)),
                "nothing follows {block:?}, which leaves"
            ),
            (_, &[to]) => reaches(next, block, to),
            (Exit::Switch { values, otherwise }, _) if values.len() == 1 => {
                assert_eq!(items.get(next), Some(&Item::If), "{block:?} is an `if`");
                reaches(next + 1, block, values[0]);
                reaches(elses[&next] + 1, block, *otherwise);
            }
            (Exit::Switch { values, otherwise }, _) => {
                let Some(Item::Table {
                    values: depths,
                    otherwise: depth,
                }) = items.get(next)
                else {
                    panic!("{block:?} is a table");
                };
                assert_eq!(depths.len(), values.len());
                for (&depth, &to) in depths.iter().zip(values) {
                    branch(next, depth, block, to);
                }
                branch(next, *depth, block, *otherwise);
            }
            (Exit::Leave | Exit::Goto(_), _) => unreachable!(),
        }
    }
    validate(cfg, structured);
}

/// Encodes `structured` with placeholder code (a block that leaves
/// traps, a switch is on zero) in a function of a module, which must
/// validate.
fn validate(cfg: &Cfg, structured: &Structured) {
    let mut body = Vec::new();
    for item in &structured.items {
        match item {
            Item::Block => body.push(Instr::Block(BlockType::Empty)),
            Item::Loop => body.push(Instr::Loop(BlockType::Empty)),
            Item::If => body.extend([Instr::I32Const(0), Instr::If(BlockType::Empty)]),
            Item::Else => body.push(Instr::Else),
            Item::End => body.push(Instr::End),
            Item::Code(block) => {
                if cfg.exit(*block).targets().next().is_none() {
                    body.push(Instr::Unreachable);
                }
            }
            Item::Br(depth) => body.push(Instr::Br(*depth)),
            Item::Table { values, otherwise } => {
                body.extend([
                    Instr::I32Const(0),
                    Instr::BrTable(values.clone(), *otherwise),
                ]);
            }
        }
    }
    let mut module = Module::default();
    let ty = module.type_index(WasmSig {
        params: Vec::new(),
        results: Vec::new(),
    });
    module.functions.push(Function {
        ty,
        locals: Vec::new(),
        body,
        name: "f".to_owned(),
    });
    if let Err(error) = wasmparser::validate(&module.encode()) {
        panic!("{error}\n{structured}");
    }
}
