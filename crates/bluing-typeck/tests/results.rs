//! Checks what type checking records about a body.

use std::collections::BTreeMap;

use bluing_hir::body::{BodyOwner, Expr, ExprId, Pat, Stmt};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{
    Analysis, CrateData, CrateGraph, CrateKind, MemoryProvider, Name, VfsPath, analyze,
};
use bluing_ty::TyCx;
use bluing_ty::ty::{Mutability, Ty};
use bluing_typeck::{Adjustment, AssocValue, BindingMode, DerefStep, TypeckResults, typeck};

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
fn with_results(
    text: &str,
    name: &str,
    f: impl FnOnce(&mut TyCx<'_>, &bluing_hir::body::Body, &TypeckResults),
) {
    let checked = analyze_script(text);
    let mut cx = bluing_ty::collect(&checked.analysis, &checked.graph);
    let results: BTreeMap<BodyOwner, TypeckResults> =
        typeck(&mut cx, &checked.analysis.bodies, &[checked.script]);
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

fn let_init(body: &bluing_hir::body::Body, index: usize) -> ExprId {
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

fn show(cx: &TyCx<'_>, ty: Ty) -> String {
    cx.display(ty, None)
}

#[test]
fn literals_take_their_type_from_use_or_fall_back() {
    let text = "pub fn f() { let a = 1; let b: u8 = 2 + a; let c = 3; let d = 1.5; }";
    with_results(text, "f", |cx, body, results| {
        let a = results.expr_tys[let_init(body, 0)];
        let c = results.expr_tys[let_init(body, 2)];
        let d = results.expr_tys[let_init(body, 3)];
        assert_eq!(show(cx, a), "u8");
        assert_eq!(show(cx, c), "i32");
        assert_eq!(show(cx, d), "f64");
    });
}

#[test]
fn method_calls_record_the_method_and_receiver_adjustment() {
    let text = "
        pub struct P { pub x: i32 }
        impl P { pub fn get(&self) -> i32 { self.x } pub fn bump(&mut self) { self.x += 1; } }
        pub fn f(r: &P) -> i32 { let mut p = P { x: 1 }; p.bump(); let v = r.get(); v }
    ";
    with_results(text, "f", |cx, body, results| {
        let (get, _) = cx
            .hir
            .functions
            .iter()
            .find(|(_, f)| f.name.as_str() == "get")
            .unwrap();
        let call = let_init(body, 2);
        assert_eq!(results.method_calls[call], get);
        let Expr::MethodCall { receiver, .. } = &body.exprs[call] else {
            panic!("a method call");
        };
        // `r: &P` already has the receiver type `&P`: no adjustment.
        let adjustment = results
            .adjustments
            .get(*receiver)
            .cloned()
            .unwrap_or_default();
        assert_eq!(adjustment, Adjustment::default());
        // `p.bump()` borrows `p` mutably.
        let Expr::Block(block) = &body.exprs[body.root] else {
            unreachable!()
        };
        let Stmt::Expr { expr: bump, .. } = &block.stmts[1] else {
            panic!("a call statement")
        };
        let Expr::MethodCall { receiver, .. } = &body.exprs[*bump] else {
            panic!("a method call")
        };
        assert_eq!(
            results.adjustments[*receiver].autoref,
            Some(Mutability::Mut)
        );
    });
}

#[test]
fn field_access_through_references_records_derefs() {
    let text = "pub struct P { pub x: i32 } pub fn f(r: &&P) -> i32 { let v = r.x; v }";
    with_results(text, "f", |cx, body, results| {
        let access = let_init(body, 0);
        assert_eq!(show(cx, results.expr_tys[access]), "i32");
        assert_eq!(results.field_indices[access], 0);
        let Expr::Field { base, .. } = &body.exprs[access] else {
            panic!("a field access")
        };
        assert_eq!(
            results.adjustments[*base].derefs,
            [DerefStep::Builtin, DerefStep::Builtin]
        );
    });
}

#[test]
fn diverging_branches_coerce_to_the_other_branch() {
    let text = "pub fn f(c: bool) -> u8 { let x = if c { return 1 } else { 2u8 }; x }";
    with_results(text, "f", |cx, body, results| {
        let if_expr = let_init(body, 0);
        assert_eq!(show(cx, results.expr_tys[if_expr]), "u8");
        let Expr::If { then_branch, .. } = &body.exprs[if_expr] else {
            panic!("an if")
        };
        assert!(results.adjustments[*then_branch].never_to_any);
    });
}

/// The arms of the match that is the tail of the body's block.
fn tail_match(body: &bluing_hir::body::Body) -> &[bluing_hir::body::MatchArm] {
    let Expr::Block(block) = &body.exprs[body.root] else {
        panic!("a function body is a block");
    };
    match &body.exprs[block.tail.expect("a tail")] {
        Expr::Match { arms, .. } => arms,
        other => panic!("expected a match, found {other:?}"),
    }
}

#[test]
fn default_binding_modes_record_derefs_and_bind_by_reference() {
    let text = "pub fn f(r: &mut (u8, &(u8,))) -> u8 { match r { (a, (b,)) => *a + *b } }";
    with_results(text, "f", |cx, body, results| {
        let arm = &tail_match(body)[0];
        // The outer tuple pattern dereferences `&mut (u8, &(u8,))`.
        let adjustments = &results.pat_adjustments[arm.pat];
        assert_eq!(adjustments.len(), 1);
        assert_eq!(show(cx, adjustments[0]), "&mut (u8, &(u8,))");
        assert_eq!(show(cx, results.pat_tys[arm.pat]), "(u8, &(u8,))");
        let Pat::Tuple { elements, .. } = &body.pats[arm.pat] else {
            panic!("a tuple pattern");
        };
        // `a` binds by mutable reference.
        assert_eq!(
            results.binding_modes[elements[0]],
            BindingMode::Ref(Mutability::Mut)
        );
        let Pat::Bind { local: a, .. } = body.pats[elements[0]] else {
            panic!("a binding");
        };
        assert_eq!(show(cx, results.local_tys[a]), "&mut u8");
        // Below the shared reference, `b` binds by shared reference.
        assert_eq!(results.pat_adjustments[elements[1]].len(), 1);
        let Pat::Tuple {
            elements: inner, ..
        } = &body.pats[elements[1]]
        else {
            panic!("a tuple pattern");
        };
        assert_eq!(
            results.binding_modes[inner[0]],
            BindingMode::Ref(Mutability::Not)
        );
    });
}

#[test]
fn variant_patterns_record_what_they_match() {
    let text = "
        pub enum E { A, B(u8) }
        impl E { pub fn get(self) -> u8 { match self { Self::A => 0, E::B(n) => n } } }
    ";
    with_results(text, "get", |cx, body, results| {
        let arms = tail_match(body);
        let variant = |name: &str| {
            cx.hir
                .variants
                .iter()
                .find(|(_, v)| v.name.as_str() == name)
                .map(|(id, _)| id)
                .unwrap()
        };
        assert_eq!(
            results.pat_owners[arms[0].pat],
            FieldOwner::Variant(variant("A"))
        );
        assert_eq!(
            results.pat_owners[arms[1].pat],
            FieldOwner::Variant(variant("B"))
        );
        let Pat::Path(path) = body.pats[arms[0].pat] else {
            panic!("a path pattern");
        };
        assert_eq!(
            results.assoc_values[path],
            AssocValue::Variant(variant("A"))
        );
    });
}

#[test]
fn type_relative_variant_paths_are_constructors() {
    let text = "
        pub enum E { A, B(u8) }
        impl E { pub fn make() -> E { let a = Self::A; let b = Self::B; b(1) } }
    ";
    with_results(text, "make", |cx, body, results| {
        assert_eq!(show(cx, results.expr_tys[let_init(body, 0)]), "E");
        let b = let_init(body, 1);
        assert!(matches!(results.assoc_values[b], AssocValue::Variant(_)));
        assert!(show(cx, results.expr_tys[b]).contains("B"));
    });
}

#[test]
fn or_pattern_alternatives_give_the_shared_local_one_type() {
    let text = "pub fn f(x: (u8, u8)) -> u8 { match x { (a, 0) | (0, a) => a, _ => 1 } }";
    with_results(text, "f", |cx, body, results| {
        let arm = &tail_match(body)[0];
        let Pat::Or(alternatives) = &body.pats[arm.pat] else {
            panic!("an or-pattern");
        };
        assert_eq!(alternatives.len(), 2);
        let Expr::Path(bluing_hir::body::PathExpr::Local(a)) = body.exprs[arm.body] else {
            panic!("a local");
        };
        assert_eq!(show(cx, results.local_tys[a]), "u8");
    });
}

#[test]
fn generic_calls_record_their_inferred_arguments() {
    let text = "
        pub struct P<T> { pub x: T }
        impl<T> P<T> { pub fn get<U>(self, _u: U) -> T { self.x } }
        pub fn id<T>(x: T) -> T { x }
        pub fn f() -> u8 { let a = id(1u8); let b = P { x: a }.get(true); b }
    ";
    with_results(text, "f", |cx, body, results| {
        let call = let_init(body, 0);
        let Expr::Call { callee, .. } = &body.exprs[call] else {
            panic!("a call");
        };
        assert_eq!(show(cx, results.expr_tys[call]), "u8");
        let callee_ty = results.expr_tys[*callee];
        let bluing_ty::ty::TyKind::FnDef(_, substs) = *cx.interner.kind(callee_ty) else {
            panic!("a function item");
        };
        let args: Vec<String> = cx
            .interner
            .args(substs)
            .iter()
            .map(|arg| match arg {
                bluing_ty::ty::GenericArg::Ty(ty) => show(cx, *ty),
                other => format!("{other:?}"),
            })
            .collect();
        assert_eq!(args, ["u8"]);
        // The method's arguments: the impl's `T`, then its own `U`.
        let method_call = let_init(body, 1);
        let substs = results.call_substs[method_call];
        let args: Vec<String> = cx
            .interner
            .args(substs)
            .iter()
            .map(|arg| match arg {
                bluing_ty::ty::GenericArg::Ty(ty) => show(cx, *ty),
                other => format!("{other:?}"),
            })
            .collect();
        assert_eq!(args, ["u8", "bool"]);
    });
}

#[test]
fn trait_method_calls_record_the_trait_method_and_its_self_type() {
    let text = "
        pub trait Area { fn area(&self) -> u32; }
        pub struct S;
        impl Area for S { fn area(&self) -> u32 { 1 } }
        pub fn f(s: S) -> u32 { let a = s.area(); a }
    ";
    with_results(text, "f", |cx, body, results| {
        let call = let_init(body, 0);
        let method = results.method_calls[call];
        assert!(matches!(
            cx.hir.functions[method].container,
            bluing_hir::hir::Container::Trait(_)
        ));
        // The trait's arguments come first: its `Self` is `S`.
        let substs = results.call_substs[call];
        let bluing_ty::ty::GenericArg::Ty(self_ty) = cx.interner.args(substs)[0] else {
            panic!("a type argument");
        };
        assert_eq!(show(cx, self_ty), "S");
        // `s` is borrowed for `&self`.
        let Expr::MethodCall { receiver, .. } = &body.exprs[call] else {
            panic!("a method call");
        };
        assert_eq!(
            results.adjustments[*receiver].autoref,
            Some(Mutability::Not)
        );
    });
}

#[test]
fn overloaded_operators_record_their_trait_methods() {
    let text = "
        use std::ops::{Add, Deref};
        pub struct V(pub i32);
        impl Add for V { type Output = V; fn add(self, rhs: V) -> V { V(self.0 + rhs.0) } }
        pub struct W { pub inner: V }
        impl Deref for W { type Target = V; fn deref(&self) -> &V { &self.inner } }
        pub fn f(w: W) -> i32 { let s = V(1) + V(2); let n = w.0; s.0 + n }
    ";
    with_results(text, "f", |cx, body, results| {
        let sum = let_init(body, 0);
        let (method, _) = results.overloaded[sum];
        assert_eq!(cx.hir.functions[method].name.as_str(), "add");
        assert_eq!(show(cx, results.expr_tys[sum]), "V");
        // `w.0` reaches the field through `Deref`.
        let field = let_init(body, 1);
        let Expr::Field { base, .. } = &body.exprs[field] else {
            panic!("a field access");
        };
        assert_eq!(
            results.adjustments[*base].derefs,
            [DerefStep::Overloaded(Mutability::Not)]
        );
        assert_eq!(show(cx, results.expr_tys[field]), "i32");
    });
}
