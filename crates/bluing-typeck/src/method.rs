//! Method calls, with automatic dereferencing and referencing of the
//! receiver, probed in rustc's order: at each step of dereferencing, by
//! value, then `&`, then `&mut`, and at each of those, methods of inherent
//! impls before methods of traits. The traits are those in scope, and for a
//! generic parameter those its bounds name.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{AssocItem, GenericArgs};
use bluing_hir::{FnId, GenericOwner, ImplId, Name, TraitId};
use bluing_ty::TraitRef;
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{InferTy, Mutability, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::{AutoBorrow, PointerCoercion};

/// Where a candidate method comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Inherent(ImplId),
    Trait(TraitId),
}

/// The method a call resolves to, and how the receiver is adjusted.
struct Pick {
    method: FnId,
    source: Source,
    derefs: usize,
    autoref: Option<Mutability>,
    /// Whether the borrowed array is unsized to a slice.
    unsize: bool,
    /// The receiver's type after the adjustments.
    receiver: Ty,
}

/// The method a method call names, as written (rustc's path segment).
pub struct MethodSegment<'s> {
    pub name: &'s Name,
    pub range: TextRange,
    pub generic_args: Option<&'s GenericArgs>,
}

impl FnCtxt<'_, '_> {
    pub fn check_method_call(
        &mut self,
        expr: ExprId,
        receiver: ExprId,
        segment: MethodSegment<'_>,
        args: &[ExprId],
        expected: crate::fn_ctxt::Expectation,
    ) -> Ty {
        let MethodSegment {
            name,
            range: name_range,
            generic_args,
        } = segment;
        let receiver_ty = self.check_expr(receiver);
        // What obligations imply may tell the receiver's type.
        let receiver_ty = self.structurally_resolve(receiver_ty);
        let range = self.expr_range(expr);
        let steps = self.autoderef(receiver_ty, range);
        let Some(mut pick) = self.probe(receiver, &steps, receiver_ty, name, name_range) else {
            for &arg in args {
                self.check_expr(arg);
            }
            return self.cx.interner.error();
        };
        // A reference taken by value is reborrowed (`&*r`, `&mut *r`), as in
        // rustc, so that the call does not move it.
        if pick.autoref.is_none()
            && !pick.unsize
            && let TyKind::Ref(_, _, mutability) = self.kind(steps[pick.derefs].ty)
        {
            pick.derefs += 1;
            pick.autoref = Some(mutability);
        }
        self.results.method_calls.insert(expr, pick.method);
        let hir = self.cx.hir;
        if let Source::Inherent(_) = pick.source {
            let visible = self.cx.resolutions.def_visibilities[&bluing_hir::DefId::Fn(pick.method)]
                .is_accessible_from(hir, self.module);
            if !visible {
                self.error(range, Code::Private, format!("method `{name}` is private"));
            }
        }
        if self.cx.items.fn_sigs[pick.method].is_unsafe {
            self.require_unsafe(range, "a call to an `unsafe` method");
        }
        if pick.autoref.is_some() {
            let receiver_range = self.expr_range(receiver);
            self.reject_static_mut_ref(receiver_range, receiver);
        }
        self.apply_autoderef(receiver, &steps, pick.derefs, range);
        let adjustment = self.results.adjustments.entry(receiver).or_default();
        adjustment.borrow = pick.autoref.map(AutoBorrow::Ref);
        adjustment.two_phase = pick.autoref == Some(Mutability::Mut);
        if pick.unsize {
            adjustment.pointer = Some(PointerCoercion::Unsize);
            adjustment.target = Some(pick.receiver);
        }
        if pick.autoref == Some(Mutability::Mut) {
            self.mark_mutable_place(receiver);
        }
        let parent = match pick.source {
            Source::Inherent(impl_id) => self.instantiate(GenericOwner::Impl(impl_id), range),
            Source::Trait(trait_id) => {
                let owner = GenericOwner::Trait(trait_id);
                let substs = crate::traits::fresh_substs(self.cx, &mut self.infer, owner);
                self.register(Predicate::Trait(TraitRef { trait_id, substs }), range);
                substs
            }
        };
        let owner = GenericOwner::Fn(pick.method);
        let substs = self.path_substs_in(owner, generic_args, name_range, Some(parent), true);
        self.register_own_predicates(owner, substs, range);
        self.results.call_substs.insert(expr, substs);
        let callable = bluing_ty::ty::CallableId::Fn(pick.method);
        let (inputs, output) = self.callable_sig(callable, substs, range);
        self.unify(inputs[0], pick.receiver);
        self.check_argument_types(expr, &inputs[1..], output, expected, args);
        output
    }

    fn probe(
        &mut self,
        receiver: ExprId,
        steps: &[crate::autoderef::Step],
        receiver_ty: Ty,
        name: &Name,
        name_range: TextRange,
    ) -> Option<Pick> {
        if matches!(self.kind(receiver_ty), TyKind::Error) {
            return None;
        }
        if let [only] = steps
            && matches!(self.kind(only.ty), TyKind::Infer(InferTy::Ty(_)))
        {
            let range = self.expr_range(receiver);
            self.error(
                range,
                Code::Inference,
                "type annotations needed: the type of the receiver is not known here",
            );
            return None;
        }
        let mut steps: Vec<Ty> = steps.iter().map(|step| step.ty).collect();
        // An array is last tried as a slice, borrowed, as in rustc.
        let last = *steps.last().expect("there is a first step");
        let unsize_step = match self.kind(last) {
            TyKind::Array(element, _) => {
                steps.push(self.intern(TyKind::Slice(element)));
                Some(steps.len() - 1)
            }
            _ => None,
        };
        // Inherent candidates come from the impls of every step's type; each
        // step is then matched against all of them, as in rustc.
        let mut inherent: Vec<(ImplId, FnId)> = Vec::new();
        for &step in &steps {
            for (impl_id, item) in self.inherent_items_named(step, name, true) {
                if let AssocItem::Fn(method) = item
                    && !inherent.contains(&(impl_id, method))
                {
                    inherent.push((impl_id, method));
                }
            }
        }
        let mut traits = crate::scope::traits_in_scope(self.cx, self.module);
        for &step in &steps {
            if matches!(self.kind(step), TyKind::Param(_) | TyKind::Alias(_)) {
                for trait_id in self.bound_traits(step) {
                    if !traits.contains(&trait_id) {
                        traits.push(trait_id);
                    }
                }
            }
        }
        let trait_methods: Vec<(TraitId, FnId)> = traits
            .into_iter()
            .filter_map(|trait_id| {
                self.trait_item(trait_id, name, true)
                    .and_then(|item| match item {
                        AssocItem::Fn(method) => Some((trait_id, method)),
                        _ => None,
                    })
            })
            .collect();
        for (index, &step) in steps.iter().enumerate() {
            let unsize = unsize_step == Some(index);
            // The slice is reached from the array, which is dereferenced
            // as far as the step before it.
            let derefs = if unsize { index - 1 } else { index };
            // By value first, then `&`, then `&mut`; a slice only borrowed.
            for autoref in [None, Some(Mutability::Not), Some(Mutability::Mut)] {
                if unsize && autoref.is_none() {
                    continue;
                }
                let wanted = match autoref {
                    None => step,
                    Some(mutability) => {
                        let region = self.infer.new_region();
                        self.intern(TyKind::Ref(region, step, mutability))
                    }
                };
                let pick = |method, source| Pick {
                    method,
                    source,
                    derefs,
                    autoref,
                    unsize,
                    receiver: wanted,
                };
                for &(impl_id, method) in &inherent {
                    if self.receiver_matches(method, None, wanted) {
                        return Some(pick(method, Source::Inherent(impl_id)));
                    }
                }
                let matching: Vec<(TraitId, FnId)> = trait_methods
                    .iter()
                    .copied()
                    .filter(|&(trait_id, method)| {
                        self.receiver_matches(method, Some(trait_id), wanted)
                    })
                    .collect();
                match matching.as_slice() {
                    [] => {}
                    [(trait_id, method)] => return Some(pick(*method, Source::Trait(*trait_id))),
                    _ => {
                        let message = format!("multiple applicable items named `{name}` in scope");
                        self.error(name_range, Code::Ambiguous, message);
                        return None;
                    }
                }
            }
        }
        let innermost = *steps.last().expect("there is a first step");
        self.no_method(name_range, receiver_ty, innermost, name);
        None
    }

    /// The traits that the where clauses in scope say `ty` implements.
    pub fn bound_traits(&mut self, ty: Ty) -> Vec<TraitId> {
        let mut traits = Vec::new();
        for predicate in self.param_env.clone() {
            if let Predicate::Trait(trait_ref) = predicate
                && self.cx.trait_self_ty(trait_ref) == ty
                && !traits.contains(&trait_ref.trait_id)
            {
                traits.push(trait_ref.trait_id);
            }
        }
        traits
    }

    /// The function or constant `name` declared in a trait (only functions
    /// with a `self` parameter with `methods_only`), or its associated type.
    pub fn trait_item(
        &self,
        trait_id: TraitId,
        name: &Name,
        methods_only: bool,
    ) -> Option<AssocItem> {
        let hir = self.cx.hir;
        hir.traits[trait_id]
            .items
            .iter()
            .copied()
            .find(|&item| match item {
                AssocItem::Fn(id) => {
                    hir.functions[id].name == *name
                        && (!methods_only || hir.functions[id].self_param.is_some())
                }
                AssocItem::Const(id) => !methods_only && hir.consts[id].name.as_ref() == Some(name),
                AssocItem::TypeAlias(id) => !methods_only && hir.type_aliases[id].name == *name,
            })
    }

    /// Whether `method` takes `self` as `wanted`, for some arguments of it
    /// and its impl or trait (whose bound must then be able to hold),
    /// changing nothing.
    fn receiver_matches(&mut self, method: FnId, trait_id: Option<TraitId>, wanted: Ty) -> bool {
        let snapshot = self.infer.snapshot();
        let substs =
            crate::traits::fresh_substs(self.cx, &mut self.infer, GenericOwner::Fn(method));
        let sig = self.cx.items.fn_sigs[method];
        let receiver = self.cx.interner.tys(sig.inputs_and_output)[0];
        let receiver = bluing_ty::fold::subst(&mut self.cx.interner, receiver, substs);
        let receiver = self.erase_regions(receiver);
        let receiver = self.solver().normalize(receiver, 0).0;
        let mut matches = self.unify(receiver, wanted);
        if matches && let Some(trait_id) = trait_id {
            let count =
                bluing_ty::generics::generics_of(self.cx.hir, GenericOwner::Trait(trait_id))
                    .params
                    .len();
            let trait_args = self.cx.interner.args(substs)[..count].to_vec();
            let trait_substs = self.cx.interner.substs(trait_args);
            let predicate = Predicate::Trait(TraitRef {
                trait_id,
                substs: trait_substs,
            });
            matches = self.solver().may_hold(predicate);
        }
        self.infer.rollback_to(snapshot);
        matches
    }

    fn no_method(&mut self, range: TextRange, receiver_ty: Ty, innermost: Ty, name: &Name) {
        if self.is_std_type(innermost) {
            let message = "methods of primitive types and the standard library's types come with the standard library of milestone 6 and are not supported yet";
            self.error(range, Code::NotYetSupported, message);
            return;
        }
        let message = format!(
            "no method named `{name}` found for `{}`",
            self.display(receiver_ty)
        );
        self.error(range, Code::Unresolved, message);
    }
}
