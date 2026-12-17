//! Checks what type checking records about `as` casts.

mod support;

use bluing_hir::body::Expr;
use bluing_ty::ty::Mutability;
use bluing_typeck::{AutoBorrow, CastKind, PointerCoercion, Safety};

use support::{let_init, show, with_results};

#[test]
fn casts_record_their_kind_and_the_operand_adjustments() {
    let text = "
        fn g() {}
        pub fn f(r: &u8, a: &[u8; 2], x: u8) {
            let _a = r as *const u8 as usize;
            let _b = a as *const u8;
            let _c = g as usize;
            let _d = x as u8;
            let _e = x as char;
        }";
    with_results(text, "f", |cx, body, results| {
        let address = let_init(body, 0);
        assert_eq!(results.casts[address], CastKind::PtrAddr);
        let Expr::Cast { expr: pointer, .. } = &body.exprs[address] else {
            panic!("a cast")
        };
        // `r as *const u8` is a coercion of `r`.
        assert_eq!(results.casts[*pointer], CastKind::Coercion);
        let Expr::Cast { expr: r, .. } = &body.exprs[*pointer] else {
            panic!("a cast")
        };
        assert_eq!(
            results.adjustments[*r].borrow,
            Some(AutoBorrow::RawPtr(Mutability::Not))
        );

        let array = let_init(body, 1);
        assert_eq!(results.casts[array], CastKind::ArrayPtr);
        let Expr::Cast { expr: a, .. } = &body.exprs[array] else {
            panic!("a cast")
        };
        let target = results.adjustments[*a].target.expect("coerced");
        assert_eq!(show(cx, target), "*const [u8; 2]");

        let function = let_init(body, 2);
        assert_eq!(results.casts[function], CastKind::FnPtrAddr);
        let Expr::Cast { expr: g, .. } = &body.exprs[function] else {
            panic!("a cast")
        };
        assert_eq!(
            results.adjustments[*g].pointer,
            Some(PointerCoercion::ReifyFnPointer(Safety::Safe))
        );

        assert_eq!(results.casts[let_init(body, 3)], CastKind::Coercion);
        assert_eq!(results.casts[let_init(body, 4)], CastKind::U8Char);
    });
}
