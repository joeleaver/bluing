//! Checks which lifetimes are generic parameters and which a signature
//! binds, as rustc's `resolve_bound_vars` decides: a function's late-bound
//! lifetimes leave its generics, and an impl header's elided lifetimes are
//! the impl's parameters.

mod support;

use bluing_hir::GenericOwner;
use bluing_ty::generics::{ParamKind, generics_of};
use support::with_results;

#[test]
fn late_bound_lifetimes_and_elided_impl_parameters() {
    let text = "
        pub trait Tr<'x> {}
        pub trait Assoc<'x> { type Out; }
        pub fn projected<'a, T: Assoc<'a>>(x: <T as Assoc<'a>>::Out) {}
        pub type Direct<'a, T> = &'a T;
        pub struct S<'a>(&'a u8);
        impl<'q> Tr<'_> for (&u8, S<'q>, S<'_>) {}
        pub fn late<'a>(x: &'a u8, y: &u8) -> &'a u8 { x }
        pub fn bounded<'a: 'a, 'b>(x: &'a u8, y: &'b u8) {}
        pub fn where_clause<'a, 'b>(x: &'a u8, y: &'b u8) where 'a: 'b {}
        pub fn output<'a, 'b>(y: &'b u8) -> &'a u8 { loop {} }
        pub fn unused<'a>() {}
        pub fn through_alias<'a, 'b>(x: Direct<'a, u8>, y: S<'b>) {}
        pub fn f() {}";
    with_results(text, "f", |cx, _, _| {
        let hir = cx.hir;
        let early_lifetimes = |name: &str| {
            let (id, _) = (hir.functions.iter())
                .find(|(_, f)| f.name.as_str() == name)
                .expect("the function exists");
            (generics_of(hir, GenericOwner::Fn(id)).own().iter())
                .filter(|param| param.kind == ParamKind::Lifetime)
                .map(|param| param.name.to_string())
                .collect::<Vec<_>>()
        };
        assert!(early_lifetimes("late").is_empty());
        assert_eq!(early_lifetimes("bounded"), ["a"]);
        assert_eq!(early_lifetimes("where_clause"), ["a", "b"]);
        assert_eq!(early_lifetimes("output"), ["a"]);
        assert!(early_lifetimes("unused").is_empty());
        assert!(early_lifetimes("through_alias").is_empty());
        // In a bound, and only in a projection's arguments.
        assert_eq!(early_lifetimes("projected"), ["a"]);
        // The impl's own `'q`, then one for each elided lifetime: the trait
        // reference's first, then the self type's in order.
        let (imp, _) = (hir.impls.iter())
            .find(|(_, imp)| {
                imp.generics
                    .params
                    .first()
                    .is_some_and(|p| p.name.as_str() == "q")
            })
            .expect("the impl exists");
        let generics = generics_of(hir, GenericOwner::Impl(imp));
        let names: Vec<_> = generics.own().iter().map(|p| p.name.to_string()).collect();
        assert_eq!(names, ["q", "'_", "'_", "'_"]);
        assert_eq!(hir.impls[imp].elided_in_trait_ref, 1);
    });
}
