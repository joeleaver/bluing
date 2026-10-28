//! The stackifier on hand-built graphs, whose structure is spelled out,
//! and on every function of the MIR test programs and `std`. Each result
//! is checked to run as its graph does (`support::structured::check`:
//! every block's code once, and each edge a branch out of an enclosing
//! `block`, a branch back to an enclosing `loop`, or straight into its
//! target's code) and, with placeholder code, to validate as wasm.

mod support;

use std::fs;
use std::path::Path;

use bluing_codegen::stackify::{Cfg, Exit, Item, stackify};
use bluing_hir::GenericOwner;
use bluing_hir::body::BodyOwner;
use bluing_mir::mir::BasicBlock;
use support::structured::check;

fn bb(index: u32) -> BasicBlock {
    BasicBlock(index)
}

fn goto(index: u32) -> Exit {
    Exit::Goto(bb(index))
}

/// A `switchInt` going to these blocks for its values, else to the last.
fn switch(targets: &[u32]) -> Exit {
    let (otherwise, values) = targets.split_last().expect("an otherwise");
    Exit::Switch {
        values: values.iter().map(|&index| bb(index)).collect(),
        otherwise: bb(*otherwise),
    }
}

/// Stackifies the graph of these exits, checks the result and returns it
/// printed.
fn stackified(exits: Vec<Exit>) -> String {
    let cfg = Cfg::new(exits.into_iter().map(Some).collect());
    let structured = stackify(&cfg);
    check(&cfg, &structured);
    structured.to_string()
}

#[test]
fn straight_line() {
    let printed = stackified(vec![goto(1), goto(2), Exit::Leave]);
    assert_eq!(printed, "bb0\nbb1\nbb2\n");
}

#[test]
fn if_else() {
    // `if c { a } else { b }; c`: both arms branch out of the `block`
    // that bb3, where they merge, follows.
    let printed = stackified(vec![switch(&[1, 2]), goto(3), goto(3), Exit::Leave]);
    let expected = "\
block
  bb0
  if
    bb1
    br 1
  else
    bb2
    br 1
  end
end
bb3
";
    assert_eq!(printed, expected);
}

#[test]
fn early_return() {
    let printed = stackified(vec![switch(&[1, 2]), Exit::Leave, goto(3), Exit::Leave]);
    let expected = "\
bb0
if
  bb1
else
  bb2
  bb3
end
";
    assert_eq!(printed, expected);
}

#[test]
fn while_loop() {
    // `while c { body }`: bb1 tests, bb2 is the body, bb3 after.
    let printed = stackified(vec![goto(1), switch(&[3, 2]), goto(1), Exit::Leave]);
    let expected = "\
bb0
loop
  bb1
  if
    bb3
  else
    bb2
    br 1
  end
end
";
    assert_eq!(printed, expected);
}

#[test]
fn loops_at_the_start_and_on_themselves() {
    let printed = stackified(vec![switch(&[1, 0]), Exit::Leave]);
    let expected = "\
loop
  bb0
  if
    bb1
  else
    br 1
  end
end
";
    assert_eq!(printed, expected);
    let printed = stackified(vec![goto(1), switch(&[2, 1]), Exit::Leave]);
    let expected = "\
bb0
loop
  bb1
  if
    bb2
  else
    br 1
  end
end
";
    assert_eq!(printed, expected);
}

#[test]
fn break_out_of_nested_loops() {
    // 'outer: while a { while b { if c { break 'outer } } }
    let printed = stackified(vec![
        goto(1),
        // The outer loop's test: out to bb6.
        switch(&[6, 2]),
        // The inner loop's.
        switch(&[5, 3]),
        // `break 'outer`, to bb6, which bb1 and bb3 both go to.
        switch(&[6, 4]),
        goto(2),
        goto(1),
        Exit::Leave,
    ]);
    let expected = "\
bb0
loop
  block
    bb1
    if
      br 1
    else
      loop
        bb2
        if
          bb5
          br 4
        else
          bb3
          if
            br 4
          else
            bb4
            br 2
          end
        end
      end
    end
  end
  bb6
end
";
    assert_eq!(printed, expected);
}

#[test]
fn match_with_many_arms() {
    // A table: every target follows a `block`, the one latest in reverse
    // postorder outermost. The search follows the otherwise (bb4) first,
    // so it is last, after bb5.
    let printed = stackified(vec![
        switch(&[1, 2, 3, 4]),
        goto(5),
        goto(5),
        goto(5),
        Exit::Leave,
        Exit::Leave,
    ]);
    let expected = "\
block
  block
    block
      block
        block
          bb0
          br_table 0 1 2 4
        end
        bb1
        br 2
      end
      bb2
      br 1
    end
    bb3
    br 0
  end
  bb5
end
bb4
";
    assert_eq!(printed, expected);
}

#[test]
fn switch_with_two_targets_for_three_values() {
    // Not an `if`: that is for one value.
    let printed = stackified(vec![switch(&[1, 1, 2]), Exit::Leave, Exit::Leave]);
    let expected = "\
block
  block
    bb0
    br_table 0 0 1
  end
  bb1
end
bb2
";
    assert_eq!(printed, expected);
    // Every value to the same block is a jump.
    let printed = stackified(vec![switch(&[1, 1]), Exit::Leave]);
    assert_eq!(printed, "bb0\nbb1\n");
}

#[test]
fn long_chains_do_not_recurse() {
    let len = 100_000;
    let mut exits: Vec<Exit> = (1..len).map(goto).collect();
    exits.push(Exit::Leave);
    let printed = stackified(exits);
    assert_eq!(printed.lines().count(), len as usize);
}

#[test]
#[should_panic(expected = "irreducible")]
fn irreducible_control_flow_is_a_bug() {
    // Two ways into the cycle between bb1 and bb2.
    stackified(vec![switch(&[1, 2]), goto(2), goto(1)]);
}

/// A `switchInt` on what is a constant once monomorphized is a jump to its
/// target, and the blocks it does not go to are left out, as rustc's code
/// generation does.
#[test]
fn switches_on_constants_once_monomorphized() {
    let text = "
        fn pick<const B: bool>() -> u8 {
            if B { 1 } else { 2 }
        }
        pub fn picked() -> u8 {
            pick::<true>()
        }
    ";
    let printed = support::with_evaluator(text, |ev, analysis, script| {
        let reachability = bluing_mir::mono::Reachability::compute(ev, script);
        let mono = bluing_mir::mono::collector::collect(ev, &[(script, &reachability)]);
        let instance = (mono.items.iter())
            .find_map(|item| match *item {
                bluing_mir::mono::collector::MonoItem::Fn(instance)
                    if (instance.fn_id())
                        .is_some_and(|id| analysis.hir.functions[id].name.as_str() == "pick") =>
                {
                    Some(instance)
                }
                _ => None,
            })
            .expect("`pick::<true>` is collected");
        let id = instance.fn_id().expect("a function");
        let mir = ev.runtime_mir(BodyOwner::Fn(id)).expect("MIR");
        let identity = ev.cx.identity_substs(GenericOwner::Fn(id));
        let generic = Cfg::of_body(ev, &mir.body, identity);
        assert!(stackify(&generic).items.contains(&Item::If));
        let cfg = Cfg::of_body(ev, &mir.body, instance.substs);
        let structured = stackify(&cfg);
        check(&cfg, &structured);
        structured.to_string()
    });
    assert_eq!(printed, "bb0\nbb1\nbb3\n");
}

/// Every function of each program in `bluing-mir`'s MIR tests (and of
/// `std`, with the first), as its own generic code and as the collector
/// instantiates it.
#[test]
fn every_function_of_the_mir_programs() {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../bluing-mir/tests");
    let mut programs = Vec::new();
    for dir in ["mir", "runtime", "promoted", "mono", "statics"] {
        for entry in fs::read_dir(tests.join(dir)).expect("read the directory") {
            let path = entry.expect("read an entry").path();
            if path.extension().is_some_and(|ext| ext == "blu") {
                programs.push(path);
            }
        }
    }
    programs.sort();
    assert!(!programs.is_empty());
    let mut checked = 0;
    for (index, program) in programs.iter().enumerate() {
        let text = fs::read_to_string(program).expect("read the program");
        checked += support::with_evaluator(&text, |ev, analysis, script| {
            let reachability = bluing_mir::mono::Reachability::compute(ev, script);
            ev.q.build_other_crates();
            let mut cfgs = Vec::new();
            for &owner in analysis.bodies.keys() {
                let BodyOwner::Fn(id) = owner else {
                    continue;
                };
                let def = bluing_hir::effective_vis::VisDef::Def(bluing_hir::DefId::Fn(id));
                let module = def.parent_module(&analysis.hir);
                if index > 0 && analysis.hir.modules[module].krate != script {
                    continue;
                }
                let mir = ev.runtime_mir(owner).expect("the body has MIR");
                let substs = ev.cx.identity_substs(GenericOwner::Fn(id));
                cfgs.push(Cfg::of_body(ev, &mir.body, substs));
            }
            let mono = bluing_mir::mono::collector::collect(ev, &[(script, &reachability)]);
            assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
            for item in &mono.items {
                let bluing_mir::mono::collector::MonoItem::Fn(instance) = *item else {
                    continue;
                };
                let body = match instance.def {
                    bluing_mir::mono::instance::InstanceDef::Item(
                        bluing_ty::ty::CallableId::Fn(id),
                    ) => ev.runtime_mir(BodyOwner::Fn(id)).expect("MIR").body.clone(),
                    bluing_mir::mono::instance::InstanceDef::CloneShim(_, ty) => {
                        mono.shims[&ty].clone()
                    }
                    _ => continue,
                };
                cfgs.push(Cfg::of_body(ev, &body, instance.substs));
            }
            for cfg in &cfgs {
                check(cfg, &stackify(cfg));
            }
            cfgs.len()
        });
    }
    assert!(checked > 100, "{checked} functions");
}
