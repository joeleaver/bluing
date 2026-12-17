//! Lints rustc reports from the types of a checked body (its late lint
//! passes): `deref_nullptr`, a dereference of a null pointer written as
//! `0 as *const T`, and `invalid_reference_casting`, a shared reference
//! cast to a mutable pointer and written through, or to a pointer to more
//! than its allocation holds.

use std::collections::HashMap;

use bluing_base::lint::Lint;
use bluing_hir::body::{Expr, ExprId, Literal, LocalId, Pat, PathExpr, Stmt, UnaryOp};
use bluing_hir::hir::TypeRefKind;
use bluing_ty::ty::{Mutability, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;

/// What an expression does with the place behind a pointer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Borrow { mutable: bool },
    Assign,
}

impl FnCtxt<'_, '_> {
    /// Runs after [`FnCtxt::finish`], on final types.
    pub fn check_late_lints(&mut self) {
        let inits = self.binding_inits();
        let body = self.body;
        for (expr, kind) in body.exprs.iter() {
            if let Expr::Unary {
                op: UnaryOp::Deref,
                expr: pointer,
            } = kind
                && self.is_null_pointer(*pointer)
            {
                let range = self.expr_range(expr);
                self.lint(range, Lint::DerefNullptr, "dereferencing a null pointer");
            }
            self.check_reference_casting(expr, &inits);
        }
    }

    /// Whether `expr` is `0 as *const T` (through further casts to pointer
    /// types) and `T` is not zero-sized.
    fn is_null_pointer(&mut self, expr: ExprId) -> bool {
        let ty = self.results.expr_tys[expr];
        let TyKind::RawPtr(pointee, _) = self.kind(ty) else {
            return false;
        };
        if self
            .solver()
            .layout_of(pointee)
            .is_ok_and(|layout| layout.size == 0)
        {
            return false;
        }
        match &self.body.exprs[expr] {
            Expr::Cast { expr: inner, ty } if matches!(ty.kind, TypeRefKind::RawPtr { .. }) => {
                matches!(
                    self.body.exprs[*inner],
                    Expr::Literal(Literal::Int { value: 0, .. })
                ) || self.is_null_pointer(*inner)
            }
            _ => false,
        }
    }

    fn check_reference_casting(&mut self, expr: ExprId, inits: &HashMap<LocalId, ExprId>) {
        let Some((pointer, used)) = self.borrow_or_assign(expr) else {
            return;
        };
        let init = self.expr_or_init(pointer, inits);
        let peeled = self.peel_casts(init, inits);
        let range = self.expr_range(expr);
        if used != (Use::Borrow { mutable: false })
            && self.is_cast_from_ref_to_mut_ptr(init, peeled)
        {
            let message = match used {
                Use::Assign => {
                    "assigning to `&T` is undefined behavior, consider using an `UnsafeCell`"
                }
                Use::Borrow { .. } => {
                    "casting `&T` to `&mut T` is undefined behavior, even if the reference is \
                     unused, consider instead using an `UnsafeCell`"
                }
            };
            self.lint(range, Lint::InvalidReferenceCasting, message);
        }
        if self.is_cast_to_bigger_layout(init, peeled, inits) {
            let message = "casting references to a bigger memory layout than the backing \
                           allocation is undefined behavior, even if the reference is unused";
            self.lint(range, Lint::InvalidReferenceCasting, message);
        }
    }

    /// `&*pointer`, `&mut *pointer`, `*pointer = ..` or `*pointer op= ..`.
    fn borrow_or_assign(&self, expr: ExprId) -> Option<(ExprId, Use)> {
        let (place, used) = match self.body.exprs[expr] {
            Expr::Ref { mutable, expr } => (expr, Use::Borrow { mutable }),
            Expr::Assign { lhs, .. } | Expr::CompoundAssign { lhs, .. } => (lhs, Use::Assign),
            _ => return None,
        };
        match self.body.exprs[place] {
            Expr::Unary {
                op: UnaryOp::Deref,
                expr,
            } => Some((expr, used)),
            _ => None,
        }
    }

    /// The pointer `init` (of type `*mut T`) is a shared reference cast.
    fn is_cast_from_ref_to_mut_ptr(&mut self, init: ExprId, peeled: ExprId) -> bool {
        let end = self.results.expr_tys[init];
        if !matches!(self.kind(end), TyKind::RawPtr(_, Mutability::Mut)) {
            return false;
        }
        let start = self.results.expr_tys[peeled];
        matches!(self.kind(start), TyKind::Ref(_, _, Mutability::Not))
    }

    /// The pointer `init` is a reference cast to a pointer to a type larger
    /// than both the referenced type and the variable it borrows.
    fn is_cast_to_bigger_layout(
        &mut self,
        init: ExprId,
        peeled: ExprId,
        inits: &HashMap<LocalId, ExprId>,
    ) -> bool {
        let TyKind::RawPtr(end_pointee, _) = self.kind(self.results.expr_tys[init]) else {
            return false;
        };
        let TyKind::Ref(_, start_pointee, _) = self.kind(self.results.expr_tys[peeled]) else {
            return false;
        };
        let mut alloc = self.expr_or_init(peeled, inits);
        if let Expr::Ref { expr, .. } = self.body.exprs[alloc] {
            alloc = expr;
        }
        // `&mut x[i]`, `&mut x.field` and `&mut *x` borrow part of what
        // cannot be seen here.
        if matches!(
            self.body.exprs[alloc],
            Expr::Index { .. }
                | Expr::Field { .. }
                | Expr::Unary {
                    op: UnaryOp::Deref,
                    ..
                }
        ) {
            return false;
        }
        let alloc_ty = self.results.expr_tys[alloc];
        if matches!(
            self.kind(alloc_ty),
            TyKind::Ref(..) | TyKind::RawPtr(..) | TyKind::FnPtr(_)
        ) {
            return false;
        }
        let layout = |fcx: &mut Self, ty: Ty| fcx.solver().layout_of(ty).ok();
        let (Some(from), Some(alloc), Some(to)) = (
            layout(self, start_pointee),
            layout(self, alloc_ty),
            layout(self, end_pointee),
        ) else {
            return false;
        };
        !from.is_unsized() && to.size > from.size && to.size > alloc.size
    }

    /// `expr` through blocks without statements and `as` casts, and to
    /// the initializers of the variables it names.
    fn peel_casts(&self, mut expr: ExprId, inits: &HashMap<LocalId, ExprId>) -> ExprId {
        loop {
            expr = self.peel_blocks(expr);
            expr = match self.body.exprs[expr] {
                Expr::Cast { expr, .. } => expr,
                _ => {
                    let init = self.expr_or_init(expr, inits);
                    if init == expr {
                        return expr;
                    }
                    init
                }
            };
        }
    }

    /// The initializer of the variable `expr` names, and of the variable
    /// that names, and so on, as far as each is a plain binding of a `let`.
    fn expr_or_init(&self, expr: ExprId, inits: &HashMap<LocalId, ExprId>) -> ExprId {
        let mut expr = self.peel_blocks(expr);
        while let Expr::Path(PathExpr::Local(local)) = self.body.exprs[expr]
            && let Some(&init) = inits.get(&local)
        {
            expr = self.peel_blocks(init);
        }
        expr
    }

    /// `expr` without the blocks around it that have no statements.
    fn peel_blocks(&self, mut expr: ExprId) -> ExprId {
        while let Expr::Block(block) = &self.body.exprs[expr]
            && block.stmts.is_empty()
            && block.target.is_none()
            && let Some(tail) = block.tail
        {
            expr = tail;
        }
        expr
    }

    /// Where each variable bound by a `let` (statement or expression) as
    /// its whole, plain (not `mut`, not `ref`) pattern gets its value: a
    /// statement's initializer, or the `let` expression itself, as rustc's
    /// `expr_or_init` finds them.
    fn binding_inits(&self) -> HashMap<LocalId, ExprId> {
        let body = self.body;
        let plain_binding = |pat| match body.pats[pat] {
            Pat::Bind {
                local,
                annotation,
                subpat: None,
            } if !annotation.by_ref && !annotation.mutable => Some(local),
            _ => None,
        };
        let mut inits = HashMap::new();
        for (expr, kind) in body.exprs.iter() {
            match kind {
                Expr::Block(block) => {
                    for stmt in &block.stmts {
                        if let Stmt::Let {
                            pat,
                            init: Some(init),
                            ..
                        } = stmt
                            && let Some(local) = plain_binding(*pat)
                        {
                            inits.insert(local, *init);
                        }
                    }
                }
                Expr::Let { pat, .. } => {
                    if let Some(local) = plain_binding(*pat) {
                        inits.insert(local, expr);
                    }
                }
                _ => {}
            }
        }
        inits
    }
}
