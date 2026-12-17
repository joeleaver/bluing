//! Operators on types other than primitives, through the traits of
//! `std::ops` and `std::cmp`, as rustc does: `a + b` calls `Add::add(a, b)`,
//! `a == b` calls `PartialEq::eq(&a, &b)`, `a += b` calls
//! `AddAssign::add_assign(&mut a, b)`, `-a` calls `Neg::neg(a)`, `*a` is
//! `*Deref::deref(&a)` and `a[i]` is `*Index::index(&a, i)`; in places used
//! mutably, `DerefMut` and `IndexMut`.

use bluing_base::Code;
use bluing_hir::body::{Expr, ExprId, UnaryOp};
use bluing_hir::hir::AssocItem;
use bluing_hir::{FnId, Name};
use bluing_ty::TraitRef;
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{CallableId, GenericArg, Mutability, Substs, Ty, TyKind};

use crate::autoderef::Step;
use crate::fn_ctxt::FnCtxt;
use crate::results::AutoBorrow;

impl FnCtxt<'_, '_> {
    /// Calls `method` of the lang item trait `lang` for an operator, with
    /// `self_ty` as `Self` and `rhs` as the trait's parameter. Returns the
    /// method's return type, or `None` if the standard library has no such
    /// trait (reported).
    pub(crate) fn overloaded_call(
        &mut self,
        expr: ExprId,
        lang: &str,
        method: &str,
        self_ty: Ty,
        rhs: Option<Ty>,
    ) -> Option<Ty> {
        let range = self.expr_range(expr);
        let found = self.cx.lang_trait(lang).and_then(|trait_id| {
            match self.trait_item(trait_id, &Name::new(method), false) {
                Some(AssocItem::Fn(id)) => Some((trait_id, id)),
                _ => None,
            }
        });
        let Some((trait_id, fn_id)) = found else {
            let message = format!("the `{lang}` operator trait is not in the standard library yet");
            self.error(range, Code::NotYetSupported, message);
            return None;
        };
        let mut args = vec![GenericArg::Ty(self_ty)];
        args.extend(rhs.map(GenericArg::Ty));
        let substs = self.cx.interner.substs(args);
        self.register(Predicate::Trait(TraitRef { trait_id, substs }), range);
        self.results.overloaded.insert(expr, (fn_id, substs));
        let (_, output) = self.callable_sig(CallableId::Fn(fn_id), substs, range);
        Some(output)
    }

    /// `*value` through `Deref`: the type pointed to.
    pub(crate) fn overloaded_deref(&mut self, expr: ExprId, inner: ExprId, inner_ty: Ty) -> Ty {
        let error = self.cx.interner.error();
        let Some(output) = self.overloaded_call(expr, "deref", "deref", inner_ty, None) else {
            return error;
        };
        self.results.adjustments.entry(inner).or_default().borrow =
            Some(AutoBorrow::Ref(Mutability::Not));
        self.pointee(output)
    }

    /// `base[index]` through `Index`, on the type autoderef reached in
    /// `count` steps, if that type may implement it.
    pub(crate) fn overloaded_index(
        &mut self,
        expr: ExprId,
        base: ExprId,
        steps: &[Step],
        count: usize,
        index_ty: Ty,
    ) -> Option<Ty> {
        let trait_id = self.cx.lang_trait("index")?;
        let self_ty = steps[count].ty;
        let substs = self
            .cx
            .interner
            .substs(vec![GenericArg::Ty(self_ty), GenericArg::Ty(index_ty)]);
        let predicate = Predicate::Trait(TraitRef { trait_id, substs });
        if !self.solver().may_hold(predicate) {
            return None;
        }
        let range = self.expr_range(expr);
        self.apply_autoderef(base, steps, count, range);
        self.results.adjustments.entry(base).or_default().borrow =
            Some(AutoBorrow::Ref(Mutability::Not));
        let output = self.overloaded_call(expr, "index", "index", self_ty, Some(index_ty))?;
        Some(self.pointee(output))
    }

    /// The type a reference returned by `deref` or `index` points to.
    fn pointee(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Ref(_, pointee, _) => pointee,
            _ => self.cx.interner.error(),
        }
    }

    /// `expr` is a place used mutably (assigned to, borrowed with `&mut`,
    /// or the receiver of a `&mut self` method): its overloaded
    /// dereferences and indexing use `DerefMut` and `IndexMut`.
    pub(crate) fn mark_mutable_place(&mut self, expr: ExprId) {
        let range = self.expr_range(expr);
        if let Some(&ty) = self.results.expr_tys.get(expr) {
            self.make_derefs_mutable(expr, ty, range);
        }
        let body = self.body;
        match &body.exprs[expr] {
            Expr::Unary {
                op: UnaryOp::Deref,
                expr: inner,
            } => {
                if self.results.overloaded.contains_idx(expr) {
                    self.make_overloaded_mutable(expr, "deref_mut", "deref_mut", *inner);
                }
                self.mark_mutable_place(*inner);
            }
            Expr::Index { base, .. } => {
                if self.results.overloaded.contains_idx(expr) {
                    self.make_overloaded_mutable(expr, "index_mut", "index_mut", *base);
                }
                self.mark_mutable_place(*base);
            }
            Expr::Field { base, .. } => self.mark_mutable_place(*base),
            _ => {}
        }
    }

    /// Switches an overloaded dereference or index to its mutable trait.
    fn make_overloaded_mutable(&mut self, expr: ExprId, lang: &str, method: &str, operand: ExprId) {
        let range = self.expr_range(expr);
        let Some(&(_, substs)) = self.results.overloaded.get(expr) else {
            return;
        };
        let found: Option<(bluing_hir::TraitId, FnId)> =
            self.cx.lang_trait(lang).and_then(|trait_id| {
                match self.trait_item(trait_id, &Name::new(method), false) {
                    Some(AssocItem::Fn(id)) => Some((trait_id, id)),
                    _ => None,
                }
            });
        let Some((trait_id, fn_id)) = found else {
            return;
        };
        let substs: Substs = substs;
        self.register(Predicate::Trait(TraitRef { trait_id, substs }), range);
        self.results.overloaded.insert(expr, (fn_id, substs));
        self.results.adjustments.entry(operand).or_default().borrow =
            Some(AutoBorrow::Ref(Mutability::Mut));
    }
}
