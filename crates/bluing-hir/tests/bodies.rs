//! Checks what names inside bodies resolve to.

mod support;

use bluing_hir::body::{Body, BreakTarget, Expr, ExprId, LoopSource, Pat, PathExpr, Stmt};
use bluing_hir::resolve::{PathRes, Res};
use bluing_hir::{Analysis, BodyOwner, DefId};
use support::{analyze_files, render};

fn analyze_ok(text: &str) -> Analysis {
    let analysis = analyze_files(&[("main.blu", text)]);
    assert!(analysis.diagnostics.is_empty(), "{}", render(&analysis));
    analysis
}

fn body<'a>(analysis: &'a Analysis, fn_name: &str) -> &'a Body {
    let (id, _) = analysis
        .hir
        .functions
        .iter()
        .find(|(_, f)| f.name.as_str() == fn_name)
        .unwrap_or_else(|| panic!("no function `{fn_name}`"));
    &analysis.bodies[&BodyOwner::Fn(id)]
}

/// The statements of the body's outer block.
fn stmts(body: &Body) -> &[Stmt] {
    match &body.exprs[body.root] {
        Expr::Block(block) => &block.stmts,
        other => panic!("expected a block, found {other:?}"),
    }
}

fn let_init(body: &Body, index: usize) -> ExprId {
    match &stmts(body)[index] {
        Stmt::Let {
            init: Some(init), ..
        } => *init,
        other => panic!("expected `let` with an initializer, found {other:?}"),
    }
}

fn let_local(body: &Body, index: usize) -> bluing_hir::body::LocalId {
    match &stmts(body)[index] {
        Stmt::Let { pat, .. } => match body.pats[*pat] {
            Pat::Bind { local, .. } => local,
            ref other => panic!("expected a binding, found {other:?}"),
        },
        other => panic!("expected `let`, found {other:?}"),
    }
}

#[test]
fn a_later_let_shadows_an_earlier_one_but_not_in_its_own_initializer() {
    let analysis = analyze_ok("pub fn f() { let x = 1; let x = x; let y = x; }");
    let body = body(&analysis, "f");
    let first = let_local(body, 0);
    let second = let_local(body, 1);
    assert!(matches!(body.exprs[let_init(body, 1)], Expr::Path(PathExpr::Local(l)) if l == first));
    assert!(matches!(body.exprs[let_init(body, 2)], Expr::Path(PathExpr::Local(l)) if l == second));
}

#[test]
fn labeled_break_targets_the_named_loop() {
    let analysis = analyze_ok("pub fn f() { 'outer: loop { loop { break 'outer; } } }");
    let body = body(&analysis, "f");
    let outer = body
        .exprs
        .iter()
        .find_map(|(id, e)| {
            matches!(e, Expr::Loop { target, .. } if *target == BreakTarget(0)).then_some(id)
        })
        .expect("the outer loop is target 0");
    assert_eq!(body.break_targets[0], outer);
    let break_target = body
        .exprs
        .iter()
        .find_map(|(_, e)| match e {
            Expr::Break { target, .. } => Some(*target),
            _ => None,
        })
        .expect("a break");
    assert_eq!(break_target, BreakTarget(0));
}

#[test]
fn item_and_struct_paths_resolve() {
    let analysis = analyze_ok(
        "pub struct P { pub x: i32 }
         fn helper() -> i32 { 1 }
         pub fn f() { let p = P { x: helper() }; }",
    );
    let body = body(&analysis, "f");
    let (helper, _) = analysis
        .hir
        .functions
        .iter()
        .find(|(_, f)| f.name.as_str() == "helper")
        .unwrap();
    let (p, _) = analysis
        .hir
        .structs
        .iter()
        .find(|(_, s)| s.name.as_str() == "P")
        .unwrap();
    let Expr::Struct { path, fields, .. } = &body.exprs[let_init(body, 0)] else {
        panic!("expected a struct literal");
    };
    assert_eq!(
        body.path_res(path),
        Some(PathRes::full(Res::Def(DefId::Struct(p))))
    );
    let Expr::Call { callee, .. } = &body.exprs[fields[0].value] else {
        panic!("expected a call");
    };
    let Expr::Path(PathExpr::Item(callee)) = &body.exprs[*callee] else {
        panic!("expected a path");
    };
    assert_eq!(
        body.path_res(callee),
        Some(PathRes::full(Res::Def(DefId::Fn(helper))))
    );
}

/// The locals bound by the pattern `pat`, in the order they appear.
fn pat_locals(body: &Body, pat: bluing_hir::body::PatId, out: &mut Vec<bluing_hir::body::LocalId>) {
    match &body.pats[pat] {
        Pat::Bind { local, subpat, .. } => {
            out.push(*local);
            if let Some(subpat) = subpat {
                pat_locals(body, *subpat, out);
            }
        }
        Pat::Or(alternatives) => {
            for &alternative in alternatives {
                pat_locals(body, alternative, out);
            }
        }
        Pat::TupleStruct { elements, .. } | Pat::Tuple { elements, .. } => {
            for &element in elements {
                pat_locals(body, element, out);
            }
        }
        _ => {}
    }
}

/// The arms of the match that is the tail of the body's block.
fn tail_match(body: &Body) -> (ExprId, &[bluing_hir::body::MatchArm]) {
    let Expr::Block(block) = &body.exprs[body.root] else {
        panic!("a function body is a block");
    };
    let tail = block.tail.expect("a tail expression");
    match &body.exprs[tail] {
        Expr::Match { scrutinee, arms } => (*scrutinee, arms),
        other => panic!("expected a match, found {other:?}"),
    }
}

#[test]
fn alternatives_of_an_or_pattern_bind_the_same_locals() {
    let analysis = analyze_ok(
        "pub enum E { A(u8), B(u8) }
         pub fn f(e: E) -> u8 { match e { E::A(x) | E::B(x) => x } }",
    );
    let body = body(&analysis, "f");
    let (_, arms) = tail_match(body);
    let mut locals = Vec::new();
    pat_locals(body, arms[0].pat, &mut locals);
    assert_eq!(locals.len(), 2);
    assert_eq!(locals[0], locals[1]);
    assert!(matches!(body.exprs[arms[0].body], Expr::Path(PathExpr::Local(l)) if l == locals[0]));
}

#[test]
fn a_lone_name_of_a_constant_or_unit_variant_is_a_path_pattern() {
    let analysis = analyze_ok(
        "pub const C: u8 = 1;
         pub fn f(x: u8) -> u8 { match x { C => 0, y => y } }",
    );
    let body = body(&analysis, "f");
    let (_, arms) = tail_match(body);
    let Pat::Path(expr) = body.pats[arms[0].pat] else {
        panic!(
            "expected a path pattern, found {:?}",
            body.pats[arms[0].pat]
        );
    };
    let Expr::Path(PathExpr::Item(path)) = &body.exprs[expr] else {
        panic!("expected an item path");
    };
    assert!(matches!(
        body.path_res(path).map(|res| res.base),
        Some(Res::Def(DefId::Const(_)))
    ));
    assert!(matches!(body.pats[arms[1].pat], Pat::Bind { .. }));
}

#[test]
fn let_chain_bindings_are_in_scope_in_later_conditions_and_the_then_branch_only() {
    let analysis = analyze_ok(
        "pub fn f(t: (u8, u8), x: u8) -> u8 {
             if let (x, y) = t && let 1 = y { x } else { x }
         }",
    );
    let body = body(&analysis, "f");
    let Expr::Block(block) = &body.exprs[body.root] else {
        unreachable!()
    };
    let Expr::If {
        condition,
        then_branch,
        else_branch: Some(else_branch),
    } = &body.exprs[block.tail.unwrap()]
    else {
        panic!("expected an if with else");
    };
    let Expr::Binary { lhs, rhs, .. } = &body.exprs[*condition] else {
        panic!("expected a let chain");
    };
    let Expr::Let { pat, .. } = &body.exprs[*lhs] else {
        panic!("expected a let");
    };
    let mut bound = Vec::new();
    pat_locals(body, *pat, &mut bound);
    let Expr::Let { scrutinee, .. } = &body.exprs[*rhs] else {
        panic!("expected a let");
    };
    let tail = |block: ExprId| match &body.exprs[block] {
        Expr::Block(block) => match body.exprs[block.tail.unwrap()] {
            Expr::Path(PathExpr::Local(local)) => local,
            ref other => panic!("expected a local, found {other:?}"),
        },
        other => panic!("expected a block, found {other:?}"),
    };
    // `y` in the second `let` is the first `let`'s binding.
    assert!(matches!(body.exprs[*scrutinee], Expr::Path(PathExpr::Local(l)) if l == bound[1]));
    assert_eq!(tail(*then_branch), bound[0]);
    // In `else`, `x` is the parameter.
    assert_ne!(tail(*else_branch), bound[0]);
    assert_eq!(body.locals[tail(*else_branch)].name.as_str(), "x");
}

#[test]
fn let_else_bindings_are_not_in_scope_in_the_else_block() {
    let analysis =
        analyze_ok("pub fn f(t: (u8, u8), a: u8) -> u8 { let (a, 1) = t else { return a }; a }");
    let body = body(&analysis, "f");
    let Stmt::Let {
        pat,
        else_branch: Some(else_branch),
        ..
    } = &stmts(body)[0]
    else {
        panic!("expected `let ... else`");
    };
    let mut bound = Vec::new();
    pat_locals(body, *pat, &mut bound);
    let Expr::Block(else_block) = &body.exprs[*else_branch] else {
        panic!("expected a block");
    };
    let Expr::Return(Some(value)) = &body.exprs[else_block.tail.unwrap()] else {
        panic!("expected `return a`");
    };
    assert!(matches!(body.exprs[*value], Expr::Path(PathExpr::Local(l)) if l != bound[0]));
}

#[test]
fn destructuring_assignments_become_a_let_and_assignments() {
    let analysis = analyze_ok("pub fn f(mut a: u8, mut b: u8) { (a, b) = (b, a); }");
    let body = body(&analysis, "f");
    let Stmt::Expr { expr, .. } = &stmts(body)[0] else {
        panic!("expected an expression statement");
    };
    let Expr::Block(block) = &body.exprs[*expr] else {
        panic!("expected the desugared block");
    };
    let Stmt::Let {
        pat,
        from_assignment: true,
        ..
    } = &block.stmts[0]
    else {
        panic!("expected the desugared `let`");
    };
    let mut fresh = Vec::new();
    pat_locals(body, *pat, &mut fresh);
    assert_eq!(fresh.len(), 2);
    for (index, &local) in fresh.iter().enumerate() {
        let Stmt::Expr { expr, .. } = &block.stmts[index + 1] else {
            panic!("expected an assignment");
        };
        let Expr::Assign { lhs, rhs } = &body.exprs[*expr] else {
            panic!("expected an assignment");
        };
        assert!(matches!(body.exprs[*rhs], Expr::Path(PathExpr::Local(l)) if l == local));
        let Expr::Path(PathExpr::Local(place)) = body.exprs[*lhs] else {
            panic!("expected a local place");
        };
        assert_eq!(body.locals[place].name.as_str(), ["a", "b"][index]);
    }
}

#[test]
fn while_loops_desugar_to_loop_if_break() {
    let analysis = analyze_ok("pub fn f(c: bool) { 'outer: while c { continue 'outer; } }");
    let body = body(&analysis, "f");
    let Expr::Block(root) = &body.exprs[body.root] else {
        panic!("a block")
    };
    let looped = &root.tail.expect("the loop is the tail");
    let Expr::Loop {
        body: loop_body,
        target,
        source: LoopSource::While,
    } = &body.exprs[*looped]
    else {
        panic!("a `while` loop")
    };
    let Expr::Block(block) = &body.exprs[*loop_body] else {
        panic!("a block")
    };
    assert!(block.stmts.is_empty());
    let Expr::If {
        else_branch: Some(else_branch),
        ..
    } = &body.exprs[block.tail.expect("the `if` is the tail")]
    else {
        panic!("an `if` with `else`")
    };
    let Expr::Block(else_block) = &body.exprs[*else_branch] else {
        panic!("a block")
    };
    let [Stmt::Expr { expr: brk, .. }] = else_block.stmts.as_slice() else {
        panic!("one statement")
    };
    assert!(matches!(
        body.exprs[*brk],
        Expr::Break { target: t, value: None } if t == *target
    ));
}
