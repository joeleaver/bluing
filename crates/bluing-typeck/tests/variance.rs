//! Checks variance: how subtyping of an item follows from each argument's.

mod support;

use bluing_hir::GenericOwner;
use bluing_ty::variance::Variance::{Contravariant, Covariant, Invariant};
use support::with_results;

#[test]
fn variances_follow_what_items_are_made_of() {
    let text = "
        pub struct Co<'a, T>(&'a T);
        pub struct Mixed<'a, T, U>(&'a mut T, fn(U));
        pub struct Nested<T>(Co<'static, T>, *mut u8);
        pub struct Raw<T>(*mut T, *const u8);
        pub struct Rec<T> { pub next: Option<&'static Rec<T>>, pub value: T }
        pub fn f<'a: 'a, T>(x: &'a T) -> T { loop {} }";
    with_results(text, "f", |cx, _, _| {
        let hir = cx.hir;
        let strukt = |name: &str| {
            let (id, _) = hir
                .structs
                .iter()
                .find(|(_, s)| s.name.as_str() == name)
                .expect("the struct exists");
            GenericOwner::Struct(id)
        };
        assert_eq!(cx.variances_of(strukt("Co")), [Covariant, Covariant]);
        assert_eq!(
            cx.variances_of(strukt("Mixed")),
            [Covariant, Invariant, Contravariant]
        );
        assert_eq!(cx.variances_of(strukt("Nested")), [Covariant]);
        assert_eq!(cx.variances_of(strukt("Raw")), [Invariant]);
        assert_eq!(cx.variances_of(strukt("Rec")), [Covariant]);
        // A parameter a function only takes is contravariant; one it takes
        // and returns, invariant. (A late-bound lifetime is not a generic
        // parameter: `'a` is early-bound by its bound.)
        let (id, _) = hir
            .functions
            .iter()
            .find(|(_, f)| f.name.as_str() == "f")
            .expect("the function exists");
        assert_eq!(
            cx.variances_of(GenericOwner::Fn(id)),
            [Contravariant, Invariant]
        );
    });
}
