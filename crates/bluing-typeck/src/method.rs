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
    derefs: u32,
    autoref: Option<Mutability>,
    /// The receiver's type after the adjustments.
    receiver: Ty,
}

impl FnCtxt<'_, '_> {
    pub fn check_method_call(
        &mut self,
        expr: ExprId,
        receiver: ExprId,
        name: &Name,
        name_range: TextRange,
        generic_args: Option<&GenericArgs>,
        args: &[ExprId],
    ) -> Ty {
        let receiver_ty = self.check_expr(receiver);
        // What obligations imply may tell the receiver's type.
        let receiver_ty = self.structurally_resolve(receiver_ty);
        let Some(pick) = self.probe(receiver, receiver_ty, name, name_range) else {
            for &arg in args {
                self.check_expr(arg);
            }
            return self.cx.interner.error();
        };
        self.results.method_calls.insert(expr, pick.method);
        let range = self.expr_range(expr);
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
        let adjustment = self.results.adjustments.entry(receiver).or_default();
        adjustment.derefs = pick.derefs;
        adjustment.autoref = pick.autoref;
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
        let substs = self.path_substs(owner, generic_args, name_range, Some(parent));
        self.register_own_predicates(owner, substs, range);
        self.results.call_substs.insert(expr, substs);
        let callable = bluing_ty::ty::CallableId::Fn(pick.method);
        let (inputs, output) = self.callable_sig(callable, substs, range);
        self.unify(inputs[0], pick.receiver);
        self.check_args(expr, &inputs[1..], args);
        output
    }

    /// The receiver types to try: the receiver, then what it points to,
    /// repeatedly.
    fn autoderef_steps(&mut self, receiver: ExprId, ty: Ty) -> Option<Vec<Ty>> {
        let mut steps = vec![self.shallow(ty)];
        loop {
            let current = *steps.last().expect("there is a first step");
            match self.kind(current) {
                TyKind::Ref(_, pointee, _) => steps.push(self.shallow(pointee)),
                TyKind::Infer(InferTy::Ty(_)) if steps.len() == 1 => {
                    let range = self.expr_range(receiver);
                    self.error(
                        range,
                        Code::Inference,
                        "type annotations needed: the type of the receiver is not known here",
                    );
                    return None;
                }
                _ => return Some(steps),
            }
        }
    }

    fn probe(
        &mut self,
        receiver: ExprId,
        receiver_ty: Ty,
        name: &Name,
        name_range: TextRange,
    ) -> Option<Pick> {
        if matches!(self.kind(receiver_ty), TyKind::Error) {
            return None;
        }
        let steps = self.autoderef_steps(receiver, receiver_ty)?;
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
        for (derefs, &step) in steps.iter().enumerate() {
            // By value first, then `&`, then `&mut`.
            for autoref in [None, Some(Mutability::Not), Some(Mutability::Mut)] {
                let wanted = match autoref {
                    None => step,
                    Some(mutability) => {
                        self.intern(TyKind::Ref(bluing_ty::ty::Region::Erased, step, mutability))
                    }
                };
                let pick = |method, source| Pick {
                    method,
                    source,
                    derefs: derefs as u32,
                    autoref,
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
        if self
            .cx
            .simplify(innermost)
            .is_some_and(|s| !matches!(s, bluing_ty::SimplifiedType::Adt(_)))
        {
            let message = "methods of primitive types come with the standard library and are not supported yet";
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
