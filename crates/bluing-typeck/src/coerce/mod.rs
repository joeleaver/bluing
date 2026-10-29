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
use bluing_ty::ty::{Abi, CallableId, FnSig, InferTy, Mutability, Ty, TyKind};
use bluing_ty::variance::Variance;

pub use many::CoerceMany;

use crate::fn_ctxt::FnCtxt;
use crate::results::{Adjustment, AutoBorrow, AutoDeref, DerefStep, PointerCoercion, Safety};

/// How a coercion converts a value, the `Deref` or `DerefMut` impls its
/// overloaded dereferences use (the type dereferenced and the lang item),
/// and the type the value has after it.
#[derive(Clone, Default)]
pub struct Coercion {
    pub adjustment: Adjustment,
    pub requires: Vec<(Ty, &'static str)>,
    /// The type the value has after the coercion, when relating the types
    /// found one: the target itself, or in a least upper bound coercion
    /// the bound. `None` is the target.
    pub coerced: Option<Ty>,
}

impl Coercion {
    fn pointer(coercion: PointerCoercion) -> Coercion {
        Coercion {
            adjustment: Adjustment {
                pointer: Some(coercion),
                ..Adjustment::default()
            },
            ..Coercion::default()
        }
    }

    /// Whether the value is left as it is (apart from `!`).
    pub fn is_identity(&self) -> bool {
        let a = &self.adjustment;
        a.derefs.is_empty() && a.borrow.is_none() && a.pointer.is_none()
    }

    /// Whether this is a reborrow: `&*x` or `&mut *x` keeping the pointer's
    /// mutability, which a later coercion of the value can replace.
    pub fn is_reborrow_of(&self, ty: TyKind) -> bool {
        let a = &self.adjustment;
        match (a.derefs.as_slice(), a.borrow, a.pointer.is_none(), ty) {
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
            // rustc reports the coercion's error (`demand_coerce`).
            None => {
                self.report_mismatch(range, expected, actual);
                false
            }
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
            // As rustc, on the error path a variable is still made the
            // error type, so it is not also reported unknown.
            match (a_kind, b_kind) {
                (TyKind::Infer(InferTy::Ty(var)), _) | (_, TyKind::Infer(InferTy::Ty(var))) => {
                    let error = self.cx.interner.error();
                    let _ = self.infer.bind(&mut self.cx.interner, var, error);
                }
                _ => {}
            }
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
            return self.relate_then(a, b, Coercion::default());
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
            TyKind::FnPtr(sig) => self.coerce_from_fn_pointer(a, sig, b),
            _ => self.relate_then(a, b, Coercion::default()),
        }
    }

    /// The type a value of `a` has as one of `b`, as rustc's coercions
    /// relate them: `a` a subtype of `b` (the result is `b`), or in a least
    /// upper bound coercion their bound. Inference is left as it was if
    /// there is none.
    fn coerce_relate(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        if self.coerce_lub {
            self.lub(b, a)
        } else {
            self.sub(a, b).then_some(b)
        }
    }

    /// `coercion` if `a` relates to `b` (see [`Self::coerce_relate`]).
    fn relate_then(&mut self, a: Ty, b: Ty, mut coercion: Coercion) -> Option<Coercion> {
        coercion.coerced = Some(self.coerce_relate(a, b)?);
        Some(coercion)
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
            _ => return self.relate_then(a, b, Coercion::default()),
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
                ..Coercion::default()
            }
        } else if from != to {
            Coercion::pointer(PointerCoercion::MutToConstPointer)
        } else {
            Coercion::default()
        };
        self.relate_then(raw, b, coercion)
    }

    /// A reference to a reference: a reborrow, through as many
    /// dereferences (built-in or through `Deref`) as it takes for the
    /// pointee to be the expected one. As rustc's, the borrow's lifetime is
    /// the target's (in a least upper bound coercion, the source's for a
    /// single dereference), and `&*x` is left out when the result is `x`'s
    /// very type (its lifetime the same, not only equal in name).
    fn coerce_borrowed_pointer(
        &mut self,
        a: Ty,
        b: Ty,
        to: Mutability,
        range: TextRange,
    ) -> Option<Coercion> {
        let TyKind::Ref(r_a, _, from) = self.kind(a) else {
            return self.relate_then(a, b, Coercion::default());
        };
        let TyKind::Ref(r_b, ..) = self.kind(b) else {
            unreachable!("the target is a reference")
        };
        if !coerce_mutbls(from, to) {
            return None;
        }
        let mut ty = self.structurally_resolve(a);
        let mut derefs = Vec::new();
        let mut requires = Vec::new();
        let mut borrow_region = None;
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
            let region = if !self.coerce_lub {
                r_b
            } else if derefs.len() == 1 {
                r_a
            } else {
                *borrow_region.get_or_insert_with(|| self.infer.new_region())
            };
            let candidate = self.intern(TyKind::Ref(region, ty, to));
            let Some(coerced) = self.coerce_relate(candidate, b) else {
                continue;
            };
            if coerced == a && from == Mutability::Not && derefs.len() == 1 {
                // `&*x` would be `x` itself.
                return Some(Coercion {
                    coerced: Some(coerced),
                    ..Coercion::default()
                });
            }
            return Some(Coercion {
                adjustment: Adjustment {
                    derefs,
                    borrow: Some(AutoBorrow::Ref(to)),
                    ..Adjustment::default()
                },
                requires,
                coerced: Some(coerced),
            });
        }
    }

    /// A function item to a function pointer of its signature: `unsafe`
    /// if the target is, in one step.
    fn coerce_from_fn_item(
        &mut self,
        a: Ty,
        b: Ty,
        callable: CallableId,
        substs: bluing_ty::ty::Substs,
        range: TextRange,
    ) -> Option<Coercion> {
        let TyKind::FnPtr(target) = self.kind(b) else {
            return self.relate_then(a, b, Coercion::default());
        };
        let mut sig = self.fn_item_sig(callable, substs, range);
        // A safe function may become an `unsafe` pointer; an `unsafe`
        // function a safe one never (unifying then fails).
        sig.is_unsafe |= target.is_unsafe;
        let pointer = self.intern(TyKind::FnPtr(sig));
        let coercion = Coercion::pointer(PointerCoercion::ReifyFnPointer(Safety::of(
            target.is_unsafe,
        )));
        self.relate_then_leak_check(pointer, b, coercion)
    }

    /// [`Self::relate_then`], with rustc's leak check of what relating the
    /// two adds (`ForceLeakCheck::Yes`): a coercion to a function pointer
    /// fails where the pointer's lifetimes are not as general as `b`'s.
    fn relate_then_leak_check(&mut self, a: Ty, b: Ty, coercion: Coercion) -> Option<Coercion> {
        let snapshot = self.infer.snapshot();
        let Some(coercion) = self.relate_then(a, b, coercion) else {
            self.infer.rollback_to(snapshot);
            return None;
        };
        let variance = if self.coerce_lub {
            Variance::Invariant
        } else {
            Variance::Covariant
        };
        if self.leak_check(a, b, variance) {
            self.infer.commit(snapshot);
            Some(coercion)
        } else {
            self.infer.rollback_to(snapshot);
            None
        }
    }

    /// The signature of a function item, as a function pointer has it
    /// (rustc's `sig_for_fn_def_coercion`): its late-bound and elided
    /// lifetimes bound by the pointer type.
    pub fn fn_item_sig(
        &mut self,
        callable: CallableId,
        substs: bluing_ty::ty::Substs,
        range: TextRange,
    ) -> FnSig {
        let tys = match callable {
            CallableId::Fn(id) => {
                let sig = self.cx.items.fn_sigs[id];
                let all = self.cx.interner.tys(sig.inputs_and_output).to_vec();
                all.into_iter()
                    .map(|ty| {
                        let ty = bluing_ty::fold::subst(&mut self.cx.interner, ty, substs);
                        self.normalize(ty, range)
                    })
                    .collect()
            }
            CallableId::StructCtor(_) | CallableId::VariantCtor(_) => {
                let (mut tys, output) = self.callable_sig(callable, substs, range);
                tys.push(output);
                tys
            }
        };
        let (is_unsafe, abi) = match callable {
            CallableId::Fn(id) => {
                let sig = self.cx.items.fn_sigs[id];
                (sig.is_unsafe, sig.abi)
            }
            CallableId::StructCtor(_) | CallableId::VariantCtor(_) => (false, Abi::Rust),
        };
        let sig = FnSig {
            inputs_and_output: self.cx.interner.ty_list(tys),
            is_unsafe,
            abi,
        };
        bluing_ty::binder::anonymize_sig(&mut self.cx.interner, sig)
    }

    /// A function pointer `a` of signature `sig` to `b`, which may be the
    /// `unsafe` version of it.
    fn coerce_from_fn_pointer(&mut self, a: Ty, sig: FnSig, b: Ty) -> Option<Coercion> {
        if let TyKind::FnPtr(target) = self.kind(b)
            && !sig.is_unsafe
            && target.is_unsafe
        {
            let unsafe_ptr = self.intern(TyKind::FnPtr(FnSig {
                is_unsafe: true,
                ..sig
            }));
            let coercion = Coercion::pointer(PointerCoercion::UnsafeFnPointer);
            return self.relate_then_leak_check(unsafe_ptr, b, coercion);
        }
        self.relate_then_leak_check(a, b, Coercion::default())
    }

    pub(crate) fn report_deref_limit(&mut self, ty: Ty, range: TextRange) {
        let message = format!(
            "reached the recursion limit while auto-dereferencing `{}`",
            self.display(ty)
        );
        self.error(range, Code::TraitBound, message);
    }
}
