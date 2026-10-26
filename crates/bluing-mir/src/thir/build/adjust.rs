//! Making adjustments explicit: each dereference (overloaded ones as calls
//! of `Deref::deref` or `DerefMut::deref_mut`), the borrow, and each
//! pointer coercion becomes an expression around the value.

use bluing_hir::body::ExprId as HirExprId;
use bluing_ty::ty::{FnSig, Mutability, Region, TyKind};
use bluing_typeck::{Adjustment, AutoBorrow, DerefStep, PointerCoercion};

use super::Builder;
use crate::thir::{BorrowKind, Expr, ExprKind};

impl Builder<'_, '_> {
    pub(super) fn apply_adjustment(
        &mut self,
        hir: HirExprId,
        mut expr: Expr,
        adjustment: &Adjustment,
    ) -> Expr {
        if adjustment.never_to_any {
            let target = adjustment.target.expect("a coercion records its type");
            let source = self.push(expr);
            return self.expr_for(hir, ExprKind::NeverToAny { source }, target);
        }
        for deref in &adjustment.derefs {
            let source_ty = expr.ty;
            expr = match deref.step {
                DerefStep::Builtin => {
                    let arg = self.push(expr);
                    self.expr_for(hir, ExprKind::Deref { arg }, deref.target)
                }
                DerefStep::Overloaded(mutability) => {
                    // `*Deref::deref(&value)`, or `deref_mut` and `&mut`.
                    let (lang, method) = match mutability {
                        Mutability::Not => ("deref", "deref"),
                        Mutability::Mut => ("deref_mut", "deref_mut"),
                    };
                    let method = self.lang_method(lang, method);
                    let borrowed = self.borrow(hir, expr, mutability, false);
                    let substs = self
                        .cx
                        .interner
                        .substs(vec![bluing_ty::ty::GenericArg::Ty(source_ty)]);
                    let fun = self.fn_item(hir, method, substs);
                    let ref_ty = self.cx.interner.intern(TyKind::Ref(
                        Region::Erased,
                        deref.target,
                        mutability,
                    ));
                    let args = vec![self.push(borrowed)];
                    let call = self.expr_for(
                        hir,
                        ExprKind::Call {
                            fun,
                            args,
                            from_hir_call: false,
                        },
                        ref_ty,
                    );
                    let arg = self.push(call);
                    self.expr_for(hir, ExprKind::Deref { arg }, deref.target)
                }
            };
        }
        match adjustment.borrow {
            Some(AutoBorrow::Ref(mutability)) => {
                expr = self.borrow(hir, expr, mutability, adjustment.two_phase);
            }
            Some(AutoBorrow::RawPtr(mutability)) => {
                let ty = self.cx.interner.intern(TyKind::RawPtr(expr.ty, mutability));
                let arg = self.push(expr);
                expr = self.expr_for(hir, ExprKind::RawBorrow { mutability, arg }, ty);
            }
            None => {}
        }
        let count = adjustment.pointer.len();
        for (index, &cast) in adjustment.pointer.iter().enumerate() {
            let target = adjustment.target.expect("a coercion records its type");
            // Only a reified function made `unsafe` takes two steps; the
            // first gives the safe function pointer.
            let ty = if index + 1 < count {
                match self.cx.interner.kind(target).clone() {
                    TyKind::FnPtr(sig) => self.cx.interner.intern(TyKind::FnPtr(FnSig {
                        is_unsafe: false,
                        ..sig
                    })),
                    _ => target,
                }
            } else {
                target
            };
            debug_assert!(
                index + 1 == count || cast == PointerCoercion::ReifyFnPointer,
                "only reifying comes before another pointer coercion"
            );
            let source = self.push(expr);
            expr = self.expr_for(hir, ExprKind::PointerCoercion { cast, source }, ty);
        }
        expr
    }

    fn borrow(
        &mut self,
        hir: HirExprId,
        expr: Expr,
        mutability: Mutability,
        two_phase: bool,
    ) -> Expr {
        let ty = self
            .cx
            .interner
            .intern(TyKind::Ref(Region::Erased, expr.ty, mutability));
        let kind = match mutability {
            Mutability::Not => BorrowKind::Shared,
            Mutability::Mut => BorrowKind::Mut { two_phase },
        };
        let arg = self.push(expr);
        self.expr_for(hir, ExprKind::Borrow { kind, arg }, ty)
    }
}
