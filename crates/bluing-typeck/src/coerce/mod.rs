//! Coercions, in rustc's order: unsizing (`&[T; N]` to `&[T]`), then by
//! the expected type, references to raw pointers and `*mut` to `*const`,
//! reborrows and deref coercions (`&String` to `&str`), then function items
//! to function pointers and safe function pointers to `unsafe` ones;
//! otherwise the types must be equal. `!` coerces to any type.
//!
//! An attempt changes inference only when it succeeds; what a successful
//! coercion requires (`Deref` impls of overloaded dereferences) is
//! registered when it is applied.

mod many;
mod unsize;

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_ty::ty::{CallableId, FnSig, InferTy, Mutability, Region, Ty, TyKind};

pub use many::CoerceMany;

use crate::fn_ctxt::FnCtxt;
use crate::results::{Adjustment, AutoBorrow, AutoDeref, DerefStep, PointerCoercion};

/// How a coercion converts a value, and the `Deref` or `DerefMut` impls
/// its overloaded dereferences use (the type dereferenced and the lang
/// item).
#[derive(Clone, Default)]
pub struct Coercion {
    pub adjustment: Adjustment,
    pub requires: Vec<(Ty, &'static str)>,
}

impl Coercion {
    fn pointer(coercions: Vec<PointerCoercion>) -> Coercion {
        Coercion {
            adjustment: Adjustment {
                pointer: coercions,
                ..Adjustment::default()
            },
            requires: Vec::new(),
        }
    }

    /// Whether the value is left as it is (apart from `!`).
    pub fn is_identity(&self) -> bool {
        let a = &self.adjustment;
        a.derefs.is_empty() && a.borrow.is_none() && a.pointer.is_empty()
    }

    /// Whether this is a reborrow: `&*x` or `&mut *x` keeping the pointer's
    /// mutability, which a later coercion of the value can replace.
    pub fn is_reborrow_of(&self, ty: TyKind) -> bool {
        let a = &self.adjustment;
        match (a.derefs.as_slice(), a.borrow, a.pointer.is_empty(), ty) {
            (
                [
                    AutoDeref {
                        step: DerefStep::Builtin,
                        ..
                    },
                ],
                Some(AutoBorrow::Ref(m)),
                true,
                TyKind::Ref(_, _, from),
            ) => m == from,
            _ => false,
        }
    }
}

/// Whether a pointer of mutability `from` may become one of `to`.
fn coerce_mutbls(from: Mutability, to: Mutability) -> bool {
    from == to || to == Mutability::Not
}

impl FnCtxt<'_, '_> {
    /// Converts the value of `expr`, of type `actual`, to `expected` at a
    /// coercion site, reporting a mismatch if it cannot be.
    pub fn coerce(&mut self, expr: ExprId, actual: Ty, expected: Ty) -> bool {
        let range = self.coercion_range(expr);
        match self.try_coerce(actual, expected, range) {
            Some(coercion) => {
                self.apply_coercion(expr, coercion, expected, range);
                true
            }
            None => self.demand_eq(range, expected, actual),
        }
    }

    /// Records a successful coercion of `expr`'s value to `target`.
    pub fn apply_coercion(
        &mut self,
        expr: ExprId,
        coercion: Coercion,
        target: Ty,
        range: TextRange,
    ) {
        for (ty, lang) in &coercion.requires {
            self.require_lang(*ty, lang, range);
        }
        let never = coercion.adjustment.never_to_any;
        if coercion.is_identity() && !never {
            return;
        }
        // The value is dereferenced before it is borrowed again, so even a
        // mutable borrow does not use `expr` itself as a mutable place.
        let mut adjustment = coercion.adjustment;
        adjustment.target = Some(target);
        self.results.adjustments.insert(expr, adjustment);
    }

    /// How a value of `a` coerces to `b`, if it does. Inference changes
    /// only if it does.
    pub fn try_coerce(&mut self, a: Ty, b: Ty, range: TextRange) -> Option<Coercion> {
        let a = self.shallow(a);
        let b = self.shallow(b);
        let (a_kind, b_kind) = (self.kind(a), self.kind(b));
        if matches!(a_kind, TyKind::Error) || matches!(b_kind, TyKind::Error) {
            return Some(Coercion::default());
        }
        if let TyKind::Never = a_kind {
            // A variable `!` flows into falls back to `!` if nothing else
            // decides it.
            if let TyKind::Infer(InferTy::Ty(_)) = b_kind {
                self.diverging_vars.push(b);
            }
            let mut coercion = Coercion::default();
            coercion.adjustment.never_to_any = true;
            return Some(coercion);
        }
        // Nothing is known of the value's type to coerce it by.
        if let TyKind::Infer(InferTy::Ty(_)) = a_kind {
            return self.unify_then(a, b, Coercion::default());
        }
        if let Some(coercion) = self.coerce_unsized(a, b) {
            return Some(coercion);
        }
        match b_kind {
            TyKind::RawPtr(_, mutability) => return self.coerce_raw_ptr(a, b, mutability),
            TyKind::Ref(_, _, mutability) => {
                return self.coerce_borrowed_pointer(a, b, mutability, range);
            }
            _ => {}
        }
        match a_kind {
            TyKind::FnDef(callable, substs) => {
                self.coerce_from_fn_item(a, b, callable, substs, range)
            }
            TyKind::FnPtr(sig) => self.coerce_from_safe_fn(a, sig, b, Vec::new()),
            _ => self.unify_then(a, b, Coercion::default()),
        }
    }

    /// `coercion` if `a` and `b` unify; inference is left as it was if not.
    fn unify_then(&mut self, a: Ty, b: Ty, coercion: Coercion) -> Option<Coercion> {
        self.unify_or_rollback(a, b).then_some(coercion)
    }

    pub fn unify_or_rollback(&mut self, a: Ty, b: Ty) -> bool {
        let snapshot = self.infer.snapshot();
        if self.unify(a, b) {
            self.infer.commit(snapshot);
            true
        } else {
            self.infer.rollback_to(snapshot);
            false
        }
    }

    /// A reference or raw pointer to a raw pointer: `&T` to `*const T`,
    /// `*mut T` to `*const T`.
    fn coerce_raw_ptr(&mut self, a: Ty, b: Ty, to: Mutability) -> Option<Coercion> {
        let (is_ref, pointee, from) = match self.kind(a) {
            TyKind::Ref(_, pointee, from) => (true, pointee, from),
            TyKind::RawPtr(pointee, from) => (false, pointee, from),
            _ => return self.unify_then(a, b, Coercion::default()),
        };
        if !coerce_mutbls(from, to) {
            return None;
        }
        let raw = self.intern(TyKind::RawPtr(pointee, to));
        let coercion = if is_ref {
            Coercion {
                adjustment: Adjustment {
                    derefs: vec![AutoDeref {
                        step: DerefStep::Builtin,
                        target: pointee,
                    }],
                    borrow: Some(AutoBorrow::RawPtr(to)),
                    ..Adjustment::default()
                },
                requires: Vec::new(),
            }
        } else if from != to {
            Coercion::pointer(vec![PointerCoercion::MutToConstPointer])
        } else {
            Coercion::default()
        };
        self.unify_then(raw, b, coercion)
    }

    /// A reference to a reference: a reborrow, through as many
    /// dereferences (built-in or through `Deref`) as it takes for the
    /// pointee to be the expected one.
    fn coerce_borrowed_pointer(
        &mut self,
        a: Ty,
        b: Ty,
        to: Mutability,
        range: TextRange,
    ) -> Option<Coercion> {
        let TyKind::Ref(_, _, from) = self.kind(a) else {
            return self.unify_then(a, b, Coercion::default());
        };
        if !coerce_mutbls(from, to) {
            return None;
        }
        let mut ty = self.structurally_resolve(a);
        let mut derefs = Vec::new();
        let mut requires = Vec::new();
        loop {
            let (next, how) = self.deref_step(ty)?;
            if derefs.len() >= crate::autoderef::LIMIT {
                self.report_deref_limit(a, range);
                return None;
            }
            let how = match how {
                DerefStep::Overloaded(_) => {
                    requires.push((
                        ty,
                        if to == Mutability::Mut {
                            "deref_mut"
                        } else {
                            "deref"
                        },
                    ));
                    DerefStep::Overloaded(to)
                }
                DerefStep::Builtin => DerefStep::Builtin,
            };
            derefs.push(AutoDeref {
                step: how,
                target: next,
            });
            ty = next;
            let candidate = self.intern(TyKind::Ref(Region::Erased, ty, to));
            if self.unify_or_rollback(candidate, b) {
                // `&*x` for a shared reference `x` is `x` itself.
                if derefs.len() == 1 && from == Mutability::Not && to == Mutability::Not {
                    return Some(Coercion::default());
                }
                return Some(Coercion {
                    adjustment: Adjustment {
                        derefs,
                        borrow: Some(AutoBorrow::Ref(to)),
                        ..Adjustment::default()
                    },
                    requires,
                });
            }
        }
    }

    /// A function item to a function pointer of its signature.
    fn coerce_from_fn_item(
        &mut self,
        a: Ty,
        b: Ty,
        callable: CallableId,
        substs: bluing_ty::ty::Substs,
        range: TextRange,
    ) -> Option<Coercion> {
        if !matches!(self.kind(b), TyKind::FnPtr(_)) {
            return self.unify_then(a, b, Coercion::default());
        }
        let sig = self.fn_item_sig(callable, substs, range);
        let pointer = self.intern(TyKind::FnPtr(sig));
        self.coerce_from_safe_fn(pointer, sig, b, vec![PointerCoercion::ReifyFnPointer])
    }

    /// The signature of a function item, as a function pointer has it.
    pub fn fn_item_sig(
        &mut self,
        callable: CallableId,
        substs: bluing_ty::ty::Substs,
        range: TextRange,
    ) -> FnSig {
        let (mut tys, output) = self.callable_sig(callable, substs, range);
        tys.push(output);
        let is_unsafe = match callable {
            CallableId::Fn(id) => self.cx.items.fn_sigs[id].is_unsafe,
            CallableId::StructCtor(_) | CallableId::VariantCtor(_) => false,
        };
        FnSig {
            inputs_and_output: self.cx.interner.ty_list(tys),
            is_unsafe,
        }
    }

    /// A function pointer `a` of signature `sig` (reached by `before`) to
    /// `b`, which may be the `unsafe` version of it.
    fn coerce_from_safe_fn(
        &mut self,
        a: Ty,
        sig: FnSig,
        b: Ty,
        mut before: Vec<PointerCoercion>,
    ) -> Option<Coercion> {
        if let TyKind::FnPtr(target) = self.kind(b)
            && !sig.is_unsafe
            && target.is_unsafe
        {
            let unsafe_ptr = self.intern(TyKind::FnPtr(FnSig {
                is_unsafe: true,
                ..sig
            }));
            before.push(PointerCoercion::UnsafeFnPointer);
            return self.unify_then(unsafe_ptr, b, Coercion::pointer(before));
        }
        self.unify_then(a, b, Coercion::pointer(before))
    }

    pub(crate) fn report_deref_limit(&mut self, ty: Ty, range: TextRange) {
        let message = format!(
            "reached the recursion limit while auto-dereferencing `{}`",
            self.display(ty)
        );
        self.error(range, Code::TraitBound, message);
    }
}
