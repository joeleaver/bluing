//! Runs the phases before code generation on small scripts for the tests,
//! and checks what code generation makes of them (`structured`).

// Each test binary uses only some of the helpers.
#![allow(dead_code)]

pub mod structured;

use bluing_hir::{
    Analysis, CrateData, CrateGraph, CrateKind, CrateType, MemoryProvider, Name, VfsPath,
};
use bluing_mir::Queries;
use bluing_mir::interpret::Evaluator;

/// Checks `text`, which must have no errors, evaluates its constants and
/// statics, and calls `f` with the evaluator.
pub fn with_evaluator<R>(
    text: &str,
    f: impl FnOnce(&mut Evaluator<'_, '_>, &Analysis, bluing_hir::CrateId) -> R,
) -> R {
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
        kind: CrateKind::Script {
            allow_unsafe: true,
            crate_type: CrateType::Lib,
        },
        deps: vec![std],
    });
    let mut analysis = bluing_hir::analyze(&graph, &provider).expect("roots exist");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = Queries::new(lints, &[script]);
    bluing_typeck::check_items(&mut cx, &mut queries, &[script]);
    for &owner in analysis.bodies.keys() {
        let _ = queries.typeck(&mut cx, owner);
    }
    for &owner in analysis.bodies.keys() {
        let _ = queries.check_match(&mut cx, owner);
    }
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    assert!(queries.diagnostics.is_empty(), "{:?}", queries.diagnostics);
    let mut ev = Evaluator::new(&mut cx, &mut queries);
    ev.promote_all();
    ev.evaluate_crates(&[script]);
    assert!(ev.q.diagnostics.is_empty(), "{:?}", ev.q.diagnostics);
    f(&mut ev, &analysis, script)
}
