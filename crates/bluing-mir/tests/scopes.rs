//! Checks region scopes: where locals live and when temporaries die.

use bluing_hir::body::{Body, BodyOwner, Expr, ExprId, Pat, Stmt};
use bluing_hir::{
    Analysis, CrateData, CrateGraph, CrateKind, CrateType, MemoryProvider, Name, VfsPath,
};
use bluing_mir::scope::{Scope, ScopeData, ScopeNode, ScopeTree, scope_tree};

fn analyze(text: &str) -> Analysis {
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
    graph.add(CrateData {
        name: Name::new("script"),
        root: VfsPath::new("/script/main.blu"),
        kind: CrateKind::Script {
            allow_unsafe: false,
            crate_type: CrateType::Lib,
        },
        deps: vec![std],
    });
    let analysis = bluing_hir::analyze(&graph, &provider).expect("roots exist");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    analysis
}

fn fn_body<'a>(analysis: &'a Analysis, name: &str) -> &'a Body {
    let (id, _) = analysis
        .hir
        .functions
        .iter()
        .find(|(_, f)| f.name.as_str() == name)
        .expect("the function exists");
    &analysis.bodies[&BodyOwner::Fn(id)]
}

/// The call of the function named `name` in the body.
fn call_of(body: &Body, name: &str) -> ExprId {
    body.exprs
        .iter()
        .find(|(_, expr)| match expr {
            Expr::Call { callee, .. } => match &body.exprs[*callee] {
                Expr::Path(bluing_hir::body::PathExpr::Item(path)) => path
                    .segments
                    .last()
                    .is_some_and(|s| s.name.as_str() == name),
                _ => false,
            },
            _ => false,
        })
        .map(|(id, _)| id)
        .expect("the call exists")
}

fn root_block(body: &Body) -> ExprId {
    body.root
}

fn remainder(block: ExprId, index: u32) -> Scope {
    Scope {
        node: ScopeNode::Block(block),
        data: ScopeData::Remainder(index),
    }
}

const HELPERS: &str = "fn t() -> u8 { 1 } fn id(x: &u8) -> &u8 { x } ";

fn tree(text: &str, name: &str, f: impl FnOnce(&Body, &ScopeTree)) {
    let analysis = analyze(&format!("{HELPERS}{text}"));
    let body = fn_body(&analysis, name);
    f(body, &scope_tree(body));
}

#[test]
fn borrowed_let_initializers_live_for_the_rest_of_the_block() {
    tree(
        "pub fn f() { let x = &t(); let y = id(&t()); }",
        "f",
        |body, tree| {
            let block = root_block(body);
            let extended = call_of(body, "t");
            assert_eq!(tree.temporary_scope(extended), Some(remainder(block, 0)));
            // A call's argument is not extended: it dies with the statement.
            let calls: Vec<ExprId> = body
                .exprs
                .iter()
                .filter(|(_, e)| matches!(e, Expr::Call { .. }))
                .map(|(id, _)| id)
                .collect();
            let inner_t = calls[2];
            assert_eq!(
                tree.temporary_scope(inner_t),
                Some(Scope::node(ScopeNode::Stmt { block, index: 1 }))
            );
        },
    );
}

#[test]
fn extension_goes_through_constructors_branches_and_casts() {
    let text = "pub struct W<'a>(&'a u8);
        pub fn f(c: bool) {
            let a = W(&t());
            let b = if c { &t() } else { &t() };
            let c = &t() as &u8;
        }";
    tree(text, "f", |body, tree| {
        let block = root_block(body);
        let ts: Vec<ExprId> = body
            .exprs
            .iter()
            .filter(|(_, e)| matches!(e, Expr::Call { args, .. } if args.is_empty()))
            .map(|(id, _)| id)
            .collect();
        assert_eq!(tree.temporary_scope(ts[0]), Some(remainder(block, 0)));
        assert_eq!(tree.temporary_scope(ts[1]), Some(remainder(block, 1)));
        assert_eq!(tree.temporary_scope(ts[2]), Some(remainder(block, 1)));
        assert_eq!(tree.temporary_scope(ts[3]), Some(remainder(block, 2)));
    });
}

#[test]
fn ref_bindings_extend_the_initializer() {
    tree("pub fn f() { let ref x = t(); }", "f", |body, tree| {
        let t = call_of(body, "t");
        assert_eq!(
            tree.temporary_scope(t),
            Some(remainder(root_block(body), 0))
        );
    });
}

#[test]
fn conditions_drop_their_temporaries_before_the_branches() {
    tree("pub fn f() { if *id(&t()) > 0 {} }", "f", |body, tree| {
        let t = call_of(body, "t");
        let Expr::If { condition, .. } = body
            .exprs
            .iter()
            .find(|(_, e)| matches!(e, Expr::If { .. }))
            .expect("an if")
            .1
        else {
            unreachable!()
        };
        assert_eq!(
            tree.temporary_scope(t),
            Some(Scope::node(ScopeNode::Expr(*condition)))
        );
    });
}

#[test]
fn if_let_scrutinees_live_through_the_then_branch() {
    tree(
        "pub fn f() { if let 1 = *id(&t()) {} else {} }",
        "f",
        |body, tree| {
            let t = call_of(body, "t");
            let Some((_, Expr::If { then_branch, .. })) = body
                .exprs
                .iter()
                .find(|(_, e)| matches!(e, Expr::If { .. }))
            else {
                panic!("an if")
            };
            assert_eq!(
                tree.temporary_scope(t),
                Some(Scope {
                    node: ScopeNode::Expr(*then_branch),
                    data: ScopeData::IfThenRescope
                })
            );
        },
    );
}

#[test]
fn match_scrutinee_temporaries_live_to_the_end_of_the_statement() {
    tree(
        "pub fn f() { match *id(&t()) { _ => {} } }",
        "f",
        |body, tree| {
            let t = call_of(body, "t");
            let Some((matched, _)) = body
                .exprs
                .iter()
                .find(|(_, e)| matches!(e, Expr::Match { .. }))
            else {
                panic!("a match")
            };
            // The match is the block's tail, which edition 2024 makes
            // terminating.
            assert_eq!(
                tree.temporary_scope(t),
                Some(Scope::node(ScopeNode::Expr(matched)))
            );
        },
    );
}

#[test]
fn locals_live_in_their_let_and_parameters_in_the_arguments() {
    tree("pub fn f(p: u8) { let x = p; }", "f", |body, tree| {
        let Pat::Bind { local: param, .. } = body.pats[body.params[0]] else {
            panic!("a binding")
        };
        assert_eq!(
            tree.var_scope(param),
            Some(Scope {
                node: ScopeNode::Body,
                data: ScopeData::Arguments
            })
        );
        let Expr::Block(block) = &body.exprs[body.root] else {
            panic!("a block")
        };
        let Stmt::Let { pat, .. } = &block.stmts[0] else {
            panic!("a let")
        };
        let Pat::Bind { local, .. } = body.pats[*pat] else {
            panic!("a binding")
        };
        assert_eq!(tree.var_scope(local), Some(remainder(body.root, 0)));
    });
}

#[test]
fn constants_extend_borrowed_temporaries_to_the_end_of_the_program() {
    let analysis = analyze(&format!("{HELPERS}pub const X: &u8 = &t();"));
    let (id, _) = (analysis.hir.consts.iter())
        .find(|(_, c)| c.name.as_ref().is_some_and(|name| name.as_str() == "X"))
        .expect("the constant `X`");
    let body = &analysis.bodies[&BodyOwner::Const(id)];
    let tree = scope_tree(body);
    let t = call_of(body, "t");
    assert_eq!(tree.temporary_scope(t), None);
}

#[test]
fn guard_bindings_and_temporaries_live_in_the_guard_scope() {
    tree(
        "pub fn f(o: Option<u8>) -> u8 { match o { Some(y) if let 1 = *id(&t()) => y, _ => 0 } }",
        "f",
        |body, tree| {
            let t = call_of(body, "t");
            let Some((matched, _)) = body
                .exprs
                .iter()
                .find(|(_, e)| matches!(e, Expr::Match { .. }))
            else {
                panic!("a match")
            };
            let guard = Scope {
                node: ScopeNode::Arm {
                    match_expr: matched,
                    index: 0,
                },
                data: ScopeData::MatchGuard,
            };
            assert_eq!(tree.temporary_scope(t), Some(guard));
            let (y, _) = body
                .locals
                .iter()
                .find(|(_, local)| local.name.as_str() == "y")
                .expect("a binding");
            assert_eq!(
                tree.var_scope(y),
                Some(Scope::node(ScopeNode::Arm {
                    match_expr: matched,
                    index: 0
                }))
            );
        },
    );
}
