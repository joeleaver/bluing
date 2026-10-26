//! Checks the adjustments coercions record, which MIR building follows.

mod support;

use bluing_hir::body::Expr;
use bluing_ty::ty::Mutability;
use bluing_typeck::{Adjustment, AutoBorrow, DerefStep, PointerCoercion, Safety};

use support::{let_init, show, steps, with_results};

fn reborrow(mutability: Mutability) -> (Vec<DerefStep>, Option<AutoBorrow>) {
    (vec![DerefStep::Builtin], Some(AutoBorrow::Ref(mutability)))
}

fn parts(adjustment: &Adjustment) -> (Vec<DerefStep>, Option<AutoBorrow>) {
    (steps(adjustment), adjustment.borrow)
}

#[test]
fn reborrows_dereference_then_borrow_again() {
    let text = "pub fn f(x: &mut u8) { let _a: &u8 = x; let _b: &mut u8 = x; let _c: &u8 = &1; }";
    with_results(text, "f", |cx, body, results| {
        let shared = &results.adjustments[let_init(body, 0)];
        assert_eq!(parts(shared), reborrow(Mutability::Not));
        assert_eq!(show(cx, shared.target.expect("a coercion")), "&u8");
        let unique = &results.adjustments[let_init(body, 1)];
        assert_eq!(parts(unique), reborrow(Mutability::Mut));
        // Even a shared reference coerced to its type is reborrowed: its
        // lifetime and the annotation's are different ones.
        let fresh = &results.adjustments[let_init(body, 2)];
        assert_eq!(parts(fresh), reborrow(Mutability::Not));
    });
}

#[test]
fn a_reference_already_of_the_targets_lifetime_is_not_reborrowed() {
    // As in rustc: the tail has the return type's lifetime, and so does the
    // block once its tail coerced to it; `y`'s is new (`let` gives it one).
    let text = "
        pub fn f(x: &u8) -> &u8 { x }
        pub fn g(x: &u8) -> &u8 { let y = x; y }";
    with_results(text, "f", |_, _, results| {
        assert!(results.adjustments.iter().next().is_none());
    });
    with_results(text, "g", |_, body, results| {
        let Expr::Block(block) = &body.exprs[body.root] else {
            panic!("a block")
        };
        let tail = block.tail.expect("a tail");
        assert_eq!(parts(&results.adjustments[tail]), reborrow(Mutability::Not));
        assert!(results.adjustments.get(body.root).is_none());
    });
}

#[test]
fn deref_coercions_record_each_dereference() {
    let text = "
        pub struct B(u8);
        impl std::ops::Deref for B {
            type Target = u8;
            fn deref(&self) -> &u8 { &self.0 }
        }
        impl std::ops::DerefMut for B {
            fn deref_mut(&mut self) -> &mut u8 { &mut self.0 }
        }
        pub fn f(b: &&B, m: &mut B) { let _a: &u8 = b; let _b: &mut u8 = m; }";
    with_results(text, "f", |cx, body, results| {
        let shared = &results.adjustments[let_init(body, 0)];
        let targets: Vec<String> = shared
            .derefs
            .iter()
            .map(|deref| show(cx, deref.target))
            .collect();
        assert_eq!(targets, ["&B", "B", "u8"]);
        assert_eq!(
            steps(shared),
            [
                DerefStep::Builtin,
                DerefStep::Builtin,
                DerefStep::Overloaded(Mutability::Not)
            ]
        );
        let unique = &results.adjustments[let_init(body, 1)];
        assert_eq!(
            steps(unique),
            [DerefStep::Builtin, DerefStep::Overloaded(Mutability::Mut)]
        );
        assert_eq!(unique.borrow, Some(AutoBorrow::Ref(Mutability::Mut)));
    });
}

#[test]
fn unsizing_and_pointer_coercions_record_their_kind() {
    let text = "
        fn g() {}
        pub fn f(a: &[u8; 2], m: &mut u8, p: *mut u8) {
            let _a: &[u8] = a;
            let _b: *const u8 = m;
            let _c: *const u8 = p;
            let _d: fn() = g;
        }";
    with_results(text, "f", |cx, body, results| {
        let unsized_ = &results.adjustments[let_init(body, 0)];
        assert_eq!(parts(unsized_), reborrow(Mutability::Not));
        assert_eq!(unsized_.pointer, Some(PointerCoercion::Unsize));
        assert_eq!(show(cx, unsized_.target.expect("a coercion")), "&[u8]");
        let raw = &results.adjustments[let_init(body, 1)];
        assert_eq!(raw.borrow, Some(AutoBorrow::RawPtr(Mutability::Not)));
        let to_const = &results.adjustments[let_init(body, 2)];
        assert_eq!(to_const.pointer, Some(PointerCoercion::MutToConstPointer));
        let reified = &results.adjustments[let_init(body, 3)];
        assert_eq!(
            reified.pointer,
            Some(PointerCoercion::ReifyFnPointer(Safety::Safe))
        );
    });
}

#[test]
fn branches_of_different_functions_both_become_pointers() {
    let text = "
        fn g() {}
        fn h() {}
        pub fn f(c: bool) { let _x = if c { g } else { h }; }";
    with_results(text, "f", |cx, body, results| {
        let if_expr = let_init(body, 0);
        assert_eq!(show(cx, results.expr_tys[if_expr]), "fn()");
        let Expr::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } = &body.exprs[if_expr]
        else {
            panic!("an if with else")
        };
        // The branches (their blocks) are the coercion sites.
        for branch in [*then_branch, *else_branch] {
            assert_eq!(
                results.adjustments[branch].pointer,
                Some(PointerCoercion::ReifyFnPointer(Safety::Safe))
            );
        }
    });
}

#[test]
fn earlier_branches_coerce_to_a_later_unsized_type() {
    let text = "pub fn f(c: bool, a: &[u8; 2], s: &[u8]) { let _x = if c { a } else { s }; }";
    with_results(text, "f", |cx, body, results| {
        let if_expr = let_init(body, 0);
        assert_eq!(show(cx, results.expr_tys[if_expr]), "&[u8]");
        let Expr::If { then_branch, .. } = &body.exprs[if_expr] else {
            panic!("an if")
        };
        assert_eq!(
            results.adjustments[*then_branch].pointer,
            Some(PointerCoercion::Unsize)
        );
    });
}

#[test]
fn array_receivers_unsize_to_slices() {
    let text = "
        pub trait Sum { fn sum(&self) -> u8; }
        impl Sum for [u8] { fn sum(&self) -> u8 { 0 } }
        pub fn f(a: [u8; 2]) -> u8 { a.sum() }";
    with_results(text, "f", |_, body, results| {
        let Expr::Block(block) = &body.exprs[body.root] else {
            panic!("a block")
        };
        let Expr::MethodCall { receiver, .. } = &body.exprs[block.tail.expect("a tail")] else {
            panic!("a method call")
        };
        let adjustment = &results.adjustments[*receiver];
        assert!(adjustment.derefs.is_empty());
        assert_eq!(adjustment.borrow, Some(AutoBorrow::Ref(Mutability::Not)));
        assert_eq!(adjustment.pointer, Some(PointerCoercion::Unsize));
    });
}
