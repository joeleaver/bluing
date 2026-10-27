//! Builds the THIR of small scripts for the tests.

// Each test binary uses only some of the helpers.
#![allow(dead_code)]

use bluing_hir::body::BodyOwner;
use bluing_hir::{Analysis, CrateData, CrateGraph, CrateKind, MemoryProvider, Name, VfsPath};

pub fn analyze(text: &str) -> (Analysis, CrateGraph, bluing_hir::CrateId) {
    let mut provider = MemoryProvider::new();
    for (path, text) in bluing_std::files() {
        provider.insert(VfsPath::new(format!("{}/{path}", bluing_std::DIR)), *text);
    }
    provider.insert(VfsPath::new("/script/main.blu"), text);
    let mut graph = CrateGraph::new();
    let std = graph.add(CrateData {
        name: Name::new("std"),
        root: VfsPath::new(bluing_std::ROOT),
        kind: CrateKind::Library,
        deps: Vec::new(),
    });
    let script = graph.add(CrateData {
        name: Name::new("script"),
        root: VfsPath::new("/script/main.blu"),
        kind: CrateKind::Script { allow_unsafe: true },
        deps: vec![std],
    });
    let analysis = bluing_hir::analyze(&graph, &provider).expect("roots exist");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    (analysis, graph, script)
}

/// The THIR of function `name` in `text`, printed (with scope wrappers if
/// `scopes`).
pub fn thir_of(text: &str, name: &str, scopes: bool) -> String {
    let (analysis, graph, script) = analyze(text);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let results = bluing_typeck::typeck(&mut cx, &analysis.bodies, &[script]);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let (id, _) = analysis
        .hir
        .functions
        .iter()
        .find(|(_, f)| f.name.as_str() == name)
        .expect("the function exists");
    let owner = BodyOwner::Fn(id);
    let body = &analysis.bodies[&owner];
    let tree = bluing_mir::scope::scope_tree(body);
    let (thir, root) = bluing_mir::thir::build_thir(
        &mut cx,
        &analysis.bodies,
        body,
        &results[&owner],
        &tree,
        &analysis.lint_levels.scopes,
    );
    bluing_mir::thir::print(&thir, root, &cx, scopes)
}

/// The MIR of function `name` in `text`, validated and printed.
pub fn mir_of(text: &str, name: &str) -> String {
    with_mir(text, name, |cx, env, mir| {
        let printed = bluing_mir::mir::print_body(mir, cx, Some(env.generics()));
        let problems = bluing_mir::mir::validate(mir, cx, env);
        assert!(problems.is_empty(), "{problems:#?}\n{printed}");
        printed
    })
}

/// Builds the MIR of the item named `name` in `text` and calls `f` with it.
pub fn with_mir<R>(
    text: &str,
    name: &str,
    f: impl FnOnce(&mut bluing_ty::TyCx<'_>, &mut bluing_typeck::BodyEnv, &bluing_mir::mir::Body) -> R,
) -> R {
    let (analysis, graph, script) = analyze(text);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let results = bluing_typeck::typeck(&mut cx, &analysis.bodies, &[script]);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let owner = body_owner(&analysis, name);
    let body = &analysis.bodies[&owner];
    let tree = bluing_mir::scope::scope_tree(body);
    let (thir, root) = bluing_mir::thir::build_thir(
        &mut cx,
        &analysis.bodies,
        body,
        &results[&owner],
        &tree,
        &analysis.lint_levels.scopes,
    );
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let mir = bluing_mir::build_mir(&mut cx, &mut env, body, &thir, root, &tree);
    f(&mut cx, &mut env, &mir)
}

/// The function, constant or static named `name`.
fn body_owner(analysis: &Analysis, name: &str) -> BodyOwner {
    let hir = &analysis.hir;
    if let Some((id, _)) = hir.functions.iter().find(|(_, f)| f.name.as_str() == name) {
        return BodyOwner::Fn(id);
    }
    if let Some((id, _)) = hir
        .consts
        .iter()
        .find(|(_, c)| c.name.as_ref().is_some_and(|n| n.as_str() == name))
    {
        return BodyOwner::Const(id);
    }
    let (id, _) = hir
        .statics
        .iter()
        .find(|(_, s)| s.name.as_str() == name)
        .expect("the item exists");
    BodyOwner::Static(id)
}

/// The MIR of every body of `text` that type checks, built, validated and
/// simplified, as promotion and evaluation take it.
fn built_mir(
    cx: &mut bluing_ty::TyCx<'_>,
    analysis: &Analysis,
    results: &std::collections::BTreeMap<BodyOwner, bluing_typeck::TypeckResults>,
) -> std::collections::BTreeMap<BodyOwner, bluing_mir::mir::Body> {
    let mut mir = std::collections::BTreeMap::new();
    for (&owner, results) in results {
        let body = &analysis.bodies[&owner];
        let tree = bluing_mir::scope::scope_tree(body);
        let lints = &analysis.lint_levels.scopes;
        let (thir, root) =
            bluing_mir::thir::build_thir(cx, &analysis.bodies, body, results, &tree, lints);
        let mut env = bluing_typeck::BodyEnv::new(cx, owner);
        let mut built = bluing_mir::build_mir(cx, &mut env, body, &thir, root, &tree);
        let problems = bluing_mir::mir::validate(&built, cx, &mut env);
        assert!(problems.is_empty(), "{problems:#?}");
        bluing_mir::transform::simplify_cfg(&mut built);
        mir.insert(owner, built);
    }
    mir
}

/// The MIR of the item named `name` in `text` after promotion, then the
/// bodies of the constants promoted out of it, each validated and printed.
pub fn promoted_mir_of(text: &str, name: &str) -> String {
    let (analysis, graph, script) = analyze(text);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let results = bluing_typeck::typeck(&mut cx, &analysis.bodies, &[script]);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let mir = built_mir(&mut cx, &analysis, &results);
    let owner = body_owner(&analysis, name);
    let mut ev = bluing_mir::interpret::Evaluator::new(&mut cx, &mir, &analysis.lint_levels);
    let promoted = ev.mir_promoted(owner).expect("the item has MIR");
    assert!(ev.diagnostics.is_empty(), "{:?}", ev.diagnostics);
    drop(ev);
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let bodies = std::iter::once(&promoted.body).chain(&promoted.promoted);
    let printed: Vec<String> = bodies
        .map(|body| {
            let printed = bluing_mir::mir::print_body(body, &mut cx, Some(env.generics()));
            let problems = bluing_mir::mir::validate(body, &mut cx, &mut env);
            assert!(problems.is_empty(), "{problems:#?}\n{printed}");
            printed
        })
        .collect();
    printed.join("\n")
}

/// The runtime MIR of the item named `name` in `text` (after promotion
/// and the passes after borrow checking), validated and printed.
pub fn runtime_mir_of(text: &str, name: &str) -> String {
    let (analysis, graph, script) = analyze(text);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let results = bluing_typeck::typeck(&mut cx, &analysis.bodies, &[script]);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let mir = built_mir(&mut cx, &analysis, &results);
    let owner = body_owner(&analysis, name);
    let mut ev = bluing_mir::interpret::Evaluator::new(&mut cx, &mir, &analysis.lint_levels);
    let promoted = ev.mir_promoted(owner).expect("the item has MIR");
    assert!(ev.diagnostics.is_empty(), "{:?}", ev.diagnostics);
    drop(ev);
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let mut body = (*promoted.body).clone();
    bluing_mir::transform::runtime_mir(&mut cx, &mut env, &mut body);
    let printed = bluing_mir::mir::print_body(&body, &mut cx, Some(env.generics()));
    let problems = bluing_mir::mir::validate(&body, &mut cx, &mut env);
    assert!(problems.is_empty(), "{problems:#?}\n{printed}");
    printed
}

/// The values of the statics of `text`, evaluated, as
/// `tests/statics/rustc-statics.py` prints rustc's: each static's size,
/// alignment and bytes (`__` uninitialized), pointers by what they point
/// to, and the memory of the static's own after it.
pub fn statics_of(text: &str) -> String {
    use bluing_mir::interpret::{Evaluator, GlobalAlloc};
    let (analysis, graph, script) = analyze(text);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let results = bluing_typeck::typeck(&mut cx, &analysis.bodies, &[script]);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let mir = built_mir(&mut cx, &analysis, &results);
    let mut ev = Evaluator::new(&mut cx, &mir, &analysis.lint_levels);
    ev.evaluate_crates(&[script]);
    assert!(ev.diagnostics.is_empty(), "{:?}", ev.diagnostics);
    let mut statics: Vec<_> = analysis.hir.statics.iter().collect();
    statics.sort_by_key(|(_, s)| s.loc.range.start());
    let mut out = String::new();
    for (id, s) in statics {
        out.push_str(&format!("== {}\n", s.name));
        let root = ev.globals.static_alloc(id);
        let mut own = Vec::new();
        out.push_str(&render(&ev.globals, root, &mut own, &analysis));
        let mut index = 0;
        while index < own.len() {
            let line = render(&ev.globals, own[index], &mut own, &analysis);
            out.push_str(&format!("alloc{index} {line}"));
            index += 1;
        }
    }
    return out;

    fn render(
        globals: &bluing_mir::interpret::Globals,
        alloc: bluing_mir::interpret::AllocId,
        own: &mut Vec<bluing_mir::interpret::AllocId>,
        analysis: &Analysis,
    ) -> String {
        let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(&alloc) else {
            panic!("{alloc} is evaluated memory");
        };
        let mut tokens = Vec::new();
        let mut at = 0;
        while at < memory.bytes.len() {
            if let Some(provenance) = memory.provenance.get(&(at as u64)) {
                let target = provenance.alloc;
                let offset = memory.bytes[at..at + 4]
                    .iter()
                    .rev()
                    .fold(0u64, |acc, &b| acc << 8 | u64::from(b));
                let mut label = match (globals.static_of(target), globals.allocs.get(&target)) {
                    (Some(id), _) => format!("static {}", analysis.hir.statics[id].name),
                    (None, Some(GlobalAlloc::Function { callable, .. })) => match callable {
                        bluing_ty::ty::CallableId::Fn(id) => {
                            format!("fn {}", analysis.hir.functions[*id].name)
                        }
                        other => format!("fn {other:?}"),
                    },
                    _ => {
                        if !own.contains(&target) {
                            own.push(target);
                        }
                        let index = own.iter().position(|&a| a == target).expect("added");
                        format!("alloc{index}")
                    }
                };
                if offset != 0 {
                    label.push_str(&format!("+{offset:#x}"));
                }
                if provenance.immutable {
                    label.push_str(" imm");
                }
                tokens.push(format!("<{label}>"));
                at += 4;
            } else if memory.init[at] {
                tokens.push(format!("{:02x}", memory.bytes[at]));
                at += 1;
            } else {
                tokens.push("__".to_owned());
                at += 1;
            }
        }
        format!(
            "size {}, align {}: {}\n",
            memory.bytes.len(),
            memory.align,
            tokens.join(" ")
        )
    }
}
