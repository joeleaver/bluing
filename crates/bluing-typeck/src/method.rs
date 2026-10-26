//! Method calls on inherent impls, with automatic dereferencing and
//! referencing of the receiver, probed in rustc's order.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{AssocItem, GenericArgs};
use bluing_hir::{FnId, GenericOwner, ImplId, Name};
use bluing_ty::ty::{InferTy, Mutability, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;

/// The method a call resolves to, and how the receiver is adjusted.
struct Pick {
    method: FnId,
    impl_id: ImplId,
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
        if matches!(self.kind(receiver_ty), TyKind::Infer(InferTy::Ty(_))) {
            self.select_obligations();
        }
        let Some(pick) = self.probe(receiver, receiver_ty, name, name_range) else {
            for &arg in args {
                self.check_expr(arg);
            }
            return self.cx.interner.error();
        };
        self.results.method_calls.insert(expr, pick.method);
        let range = self.expr_range(expr);
        let hir = self.cx.hir;
        let visible = self.cx.resolutions.def_visibilities[&bluing_hir::DefId::Fn(pick.method)]
            .is_accessible_from(hir, self.module);
        if !visible {
            self.error(range, Code::Private, format!("method `{name}` is private"));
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
        let impl_substs = self.instantiate(GenericOwner::Impl(pick.impl_id), range);
        let owner = GenericOwner::Fn(pick.method);
        let substs = self.path_substs(owner, generic_args, name_range, Some(impl_substs));
        self.register_own_predicates(owner, substs, range);
        self.results.call_substs.insert(expr, substs);
        let callable = bluing_ty::ty::CallableId::Fn(pick.method);
        let (inputs, output) = self.callable_sig(callable, substs);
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
        // Candidates come from the inherent impls of every step's type; each
        // step is then matched against all of them, as in rustc.
        let mut candidates: Vec<(ImplId, FnId)> = Vec::new();
        for &step in &steps {
            for (impl_id, item) in self.inherent_items_named(step, name, true) {
                if let AssocItem::Fn(method) = item
                    && !candidates.contains(&(impl_id, method))
                {
                    candidates.push((impl_id, method));
                }
            }
        }
        for (derefs, &step) in steps.iter().enumerate() {
            // By value first, then `&`, then `&mut`.
            for autoref in [None, Some(Mutability::Not), Some(Mutability::Mut)] {
                let wanted = match autoref {
                    None => step,
                    Some(mutability) => {
                        self.intern(TyKind::Ref(bluing_ty::ty::Region::Erased, step, mutability))
                    }
                };
                for &(impl_id, method) in &candidates {
                    if self.receiver_matches(method, wanted) {
                        return Some(Pick {
                            method,
                            impl_id,
                            derefs: derefs as u32,
                            autoref,
                            receiver: wanted,
                        });
                    }
                }
            }
        }
        let innermost = *steps.last().expect("there is a first step");
        self.no_method(name_range, receiver_ty, innermost, name);
        None
    }

    /// Whether `method` takes `self` as `wanted`, for some arguments of it
    /// and its impl, changing nothing.
    fn receiver_matches(&mut self, method: FnId, wanted: Ty) -> bool {
        let snapshot = self.infer.snapshot();
        let substs =
            crate::traits::fresh_substs(self.cx, &mut self.infer, GenericOwner::Fn(method));
        let sig = self.cx.items.fn_sigs[method];
        let receiver = self.cx.interner.tys(sig.inputs_and_output)[0];
        let receiver = bluing_ty::fold::subst(&mut self.cx.interner, receiver, substs);
        let receiver = self.erase_regions(receiver);
        let matches = self.unify(receiver, wanted);
        self.infer.rollback_to(snapshot);
        matches
    }

    fn no_method(&mut self, range: TextRange, receiver_ty: Ty, innermost: Ty, name: &Name) {
        if self.some_trait_has_item(name) {
            self.error(
                range,
                Code::NotYetSupported,
                "trait methods are not supported yet",
            );
            return;
        }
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
