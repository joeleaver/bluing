//! Type checks small scripts for the tests.

// Each test binary uses only some of the helpers.
#![allow(dead_code)]

use std::collections::BTreeMap;

use bluing_hir::body::{BodyOwner, Expr, ExprId, Stmt};
use bluing_hir::{
    Analysis, CrateData, CrateGraph, CrateKind, CrateType, MemoryProvider, Name, VfsPath, analyze,
};
use bluing_ty::ty::{Const, Ty};
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::{TypeckResults, body_crate, check_body, check_items};

/// The constants of these tests' types are literals and parameters, which
/// need no evaluation: evaluation is MIR's (`bluing-mir`).
pub struct NoConstants;

impl ConstEval for NoConstants {
    fn eval_anon_const(&mut self, _: &mut TyCx<'_>, _: bluing_hir::AnonConstId) -> Const {
        panic!("type checking tests evaluate no constants")
    }
}

/// Type checks the items and bodies of `script`.
fn typeck(
    cx: &mut TyCx<'_>,
    bodies: &BTreeMap<BodyOwner, bluing_hir::body::Body>,
    script: bluing_hir::CrateId,
) -> BTreeMap<BodyOwner, TypeckResults> {
    check_items(cx, &mut NoConstants, &[script]);
    let mut results = BTreeMap::new();
    for (&owner, body) in bodies {
        if body_crate(cx, owner) == script {
            results.insert(owner, check_body(cx, &mut NoConstants, body));
        }
    }
    results
}

struct Checked {
    analysis: Analysis,
    graph: CrateGraph,
    script: bluing_hir::CrateId,
}

fn analyze_script(text: &str) -> Checked {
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
            allow_unsafe: false,
            crate_type: CrateType::Lib,
        },
        deps: vec![std],
    });
    let analysis = analyze(&graph, &provider).expect("roots exist");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    Checked {
        analysis,
        graph,
        script,
    }
}

/// Type checks `text` and calls `f` with the results of function `name`.
pub fn with_results(
    text: &str,
    name: &str,
    f: impl FnOnce(&mut TyCx<'_>, &bluing_hir::body::Body, &TypeckResults),
) {
    let checked = analyze_script(text);
    let mut cx = bluing_ty::collect(&checked.analysis, &checked.graph);
    let results: BTreeMap<BodyOwner, TypeckResults> =
        typeck(&mut cx, &checked.analysis.bodies, checked.script);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let (id, _) = checked
        .analysis
        .hir
        .functions
        .iter()
        .find(|(_, function)| function.name.as_str() == name)
        .expect("the function exists");
    let owner = BodyOwner::Fn(id);
    f(&mut cx, &checked.analysis.bodies[&owner], &results[&owner]);
}

/// Type checks `text` and calls `f` with the context and the script's
/// root module.
pub fn with_cx(text: &str, f: impl FnOnce(&mut TyCx<'_>, &Analysis, bluing_hir::ModuleId)) {
    let checked = analyze_script(text);
    let mut cx = bluing_ty::collect(&checked.analysis, &checked.graph);
    let _ = typeck(&mut cx, &checked.analysis.bodies, checked.script);
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    let root = checked
        .analysis
        .hir
        .modules
        .iter()
        .find(|(_, module)| module.krate == checked.script && module.parent.is_none())
        .map(|(id, _)| id)
        .expect("the script has a root module");
    f(&mut cx, &checked.analysis, root);
}

pub fn let_init(body: &bluing_hir::body::Body, index: usize) -> ExprId {
    let Expr::Block(block) = &body.exprs[body.root] else {
        panic!("a function body is a block");
    };
    match &block.stmts[index] {
        Stmt::Let {
            init: Some(init), ..
        } => *init,
        other => panic!("expected `let` with an initializer, found {other:?}"),
    }
}

pub fn show(cx: &TyCx<'_>, ty: Ty) -> String {
    cx.display(ty, None)
}

/// The kinds of an adjustment's dereferences.
pub fn steps(adjustment: &bluing_typeck::Adjustment) -> Vec<bluing_typeck::DerefStep> {
    adjustment.derefs.iter().map(|deref| deref.step).collect()
}
