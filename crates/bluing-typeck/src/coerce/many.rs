//! Combining several values into one type: the branches of an `if` or
//! `match`, the `break` values of a loop or labeled block, the elements of
//! an array. With an expected type, each value coerces to it; otherwise
//! the values find a common type as rustc's "least upper bound" coercion
//! does: a later value coerces to the type so far, or the earlier ones
//! (unadjusted but for reborrows) coerce to the later one's, and function
//! items of different functions become function pointers.

use bluing_base::TextRange;
use bluing_hir::body::ExprId;
use bluing_ty::ty::{FnSig, Ty, TyKind};

use super::Coercion;
use crate::fn_ctxt::FnCtxt;
use crate::results::PointerCoercion;

/// Collects values that must all coerce to one type. Values of type `!`
/// coerce to anything and do not decide the type.
pub struct CoerceMany {
    expected: Option<Ty>,
    /// The common type of the values so far.
    merged: Option<Ty>,
    /// The values pushed so far, but those of type `!`.
    exprs: Vec<ExprId>,
}

impl CoerceMany {
    pub fn new(expected: Option<Ty>) -> Self {
        CoerceMany {
            expected,
            merged: None,
            exprs: Vec::new(),
        }
    }

    /// The type values must coerce to, if it is decided yet.
    pub fn target(&self) -> Option<Ty> {
        self.merged.or(self.expected)
    }

    /// Adds the value of `expr`, or an implicit value (such as the `()` of a
    /// `break` without a value) located at `range`.
    pub fn push(
        &mut self,
        fcx: &mut FnCtxt<'_, '_>,
        expr: Option<ExprId>,
        ty: Ty,
        range: TextRange,
    ) {
        if matches!(fcx.kind(ty), TyKind::Never) {
            if let Some(expr) = expr {
                fcx.coerce(expr, ty, ty);
            }
            return;
        }
        let Some(expr) = expr else {
            match self.target() {
                Some(target) => {
                    fcx.demand_eq(range, target, ty);
                }
                None => self.merged = Some(ty),
            }
            return;
        };
        let merged = match (self.merged, self.expected) {
            (None, Some(expected)) => {
                fcx.coerce(expr, ty, expected);
                expected
            }
            (None, None) => ty,
            (Some(merged), _) => match fcx.coercion_lub(&self.exprs, merged, expr, ty) {
                Some(lub) => lub,
                None => {
                    fcx.demand_eq(fcx.coercion_range(expr), merged, ty);
                    merged
                }
            },
        };
        self.merged = Some(merged);
        self.exprs.push(expr);
    }

    /// The combined type: `!` if every value was `!` (or there were none).
    pub fn complete(self, fcx: &mut FnCtxt<'_, '_>) -> Ty {
        match self.merged {
            Some(merged) => merged,
            None => fcx.intern(TyKind::Never),
        }
    }
}

impl FnCtxt<'_, '_> {
    /// The common type of earlier values `prev` (of type `prev_ty`) and
    /// `new`, adjusting them to it, or `None` if there is none.
    fn coercion_lub(
        &mut self,
        prev: &[ExprId],
        prev_ty: Ty,
        new: ExprId,
        new_ty: Ty,
    ) -> Option<Ty> {
        let new_range = self.coercion_range(new);
        if let (TyKind::FnDef(..), TyKind::FnDef(..)) = (self.kind(prev_ty), self.kind(new_ty))
            && !self.unify_or_rollback(prev_ty, new_ty)
        {
            return self.reify_both(prev, prev_ty, new, new_ty);
        }
        if let Some(coercion) = self.try_coerce(new_ty, prev_ty, new_range) {
            self.apply_coercion(new, coercion, prev_ty, new_range);
            return Some(prev_ty);
        }
        // The earlier values may coerce to the new type instead, if nothing
        // but reborrows adjusted them yet.
        for &expr in prev {
            let unadjusted = match self.results.adjustments.get(expr).cloned() {
                None => true,
                Some(adjustment) => {
                    let ty = self.results.expr_tys[expr];
                    let kind = self.kind(ty);
                    let coercion = Coercion {
                        adjustment,
                        requires: Vec::new(),
                    };
                    coercion.is_identity() || coercion.is_reborrow_of(kind)
                }
            };
            if !unadjusted {
                return None;
            }
        }
        let coercion = self.try_coerce(prev_ty, new_ty, new_range)?;
        for (index, &expr) in prev.iter().enumerate() {
            let range = self.coercion_range(expr);
            let mut coercion = coercion.clone();
            // What the coercion requires is required once.
            if index > 0 {
                coercion.requires.clear();
            }
            self.apply_coercion(expr, coercion, new_ty, range);
        }
        Some(new_ty)
    }

    /// Two different function items become function pointers of their
    /// common signature (`unsafe` if one of them is).
    fn reify_both(&mut self, prev: &[ExprId], prev_ty: Ty, new: ExprId, new_ty: Ty) -> Option<Ty> {
        let range = self.coercion_range(new);
        let (TyKind::FnDef(prev_fn, prev_substs), TyKind::FnDef(new_fn, new_substs)) =
            (self.kind(prev_ty), self.kind(new_ty))
        else {
            return None;
        };
        let prev_sig = self.fn_item_sig(prev_fn, prev_substs, range);
        let new_sig = self.fn_item_sig(new_fn, new_substs, range);
        let is_unsafe = prev_sig.is_unsafe || new_sig.is_unsafe;
        let as_pointer =
            |fcx: &mut Self, sig: FnSig| fcx.intern(TyKind::FnPtr(FnSig { is_unsafe, ..sig }));
        let pointer = as_pointer(self, prev_sig);
        let new_pointer = as_pointer(self, new_sig);
        if !self.unify_or_rollback(pointer, new_pointer) {
            return None;
        }
        let coercion = |sig: FnSig| {
            let mut pointer = vec![PointerCoercion::ReifyFnPointer];
            if is_unsafe && !sig.is_unsafe {
                pointer.push(PointerCoercion::UnsafeFnPointer);
            }
            Coercion::pointer(pointer)
        };
        for &expr in prev {
            let range = self.coercion_range(expr);
            self.apply_coercion(expr, coercion(prev_sig), pointer, range);
        }
        self.apply_coercion(new, coercion(new_sig), pointer, range);
        Some(pointer)
    }
}
