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
