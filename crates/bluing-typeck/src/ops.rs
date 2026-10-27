//! Operators, indexing, dereferencing and assignment on primitive types,
//! with rustc's built-in rules. Operators on other types go through traits
//! (`Add`, `Index`, `PartialEq`, ...), which milestone 3c adds.

use bluing_base::Code;
use bluing_hir::DefId;
use bluing_hir::body::{ArithOp, BinaryOp, CmpOp, Expr, ExprId, Literal, PathExpr, UnaryOp};
use bluing_hir::resolve::Res;
use bluing_ty::ty::{InferTy, Ty, TyKind};

use crate::fn_ctxt::{Expectation, FnCtxt};
use crate::results::AutoBorrow;

/// What an operand's type means for the built-in operators.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Integer,
    Float,
    Bool,
    /// `char`, `str` and other primitives with no arithmetic.
    OtherPrimitive,
    /// A type whose operators would come from trait impls.
    NonPrimitive,
    /// Not known yet.
    Unknown,
    Error,
}

impl FnCtxt<'_, '_> {
    fn class(&mut self, ty: Ty) -> Class {
        let ty = self.structurally_resolve(ty);
        match self.kind(ty) {
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Infer(InferTy::Int(_)) => Class::Integer,
            TyKind::Float(_) | TyKind::Infer(InferTy::Float(_)) => Class::Float,
            TyKind::Bool => Class::Bool,
            TyKind::Char | TyKind::Str | TyKind::Never => Class::OtherPrimitive,
            TyKind::Infer(InferTy::Ty(_)) => Class::Unknown,
            TyKind::Error => Class::Error,
            _ => Class::NonPrimitive,
        }
    }

    fn annotations_needed(&mut self, expr: ExprId) {
        let range = self.expr_range(expr);
        self.error(
            range,
            Code::Inference,
            "type annotations needed: the type of this value is not known here",
        );
    }

    pub fn check_unary(
        &mut self,
        expr: ExprId,
        op: UnaryOp,
        inner: ExprId,
        expected: Expectation,
    ) -> Ty {
        match op {
            UnaryOp::Deref => {
                let ty = self.check_expr(inner);
                let ty = self.structurally_resolve(ty);
                match self.kind(ty) {
                    TyKind::Ref(_, pointee, _) => pointee,
                    TyKind::RawPtr(pointee, _) => {
                        let range = self.expr_range(expr);
                        self.require_unsafe(range, "dereferencing a raw pointer");
                        pointee
                    }
                    TyKind::Error => ty,
                    TyKind::Infer(InferTy::Ty(_)) => {
                        self.annotations_needed(inner);
                        self.cx.interner.error()
                    }
                    TyKind::Adt(..) | TyKind::Param(_) | TyKind::Alias(_) => {
                        self.overloaded_deref(expr, inner, ty)
                    }
                    _ => {
                        let range = self.expr_range(expr);
                        let message = format!("type `{}` cannot be dereferenced", self.display(ty));
                        self.error(range, Code::Operator, message);
                        self.cx.interner.error()
                    }
                }
            }
            UnaryOp::Not | UnaryOp::Neg => {
                let ty = self.check_expr_with(inner, expected);
                // A literal under a chain of negations counts as negated
                // (for `overflowing_literals`) when the chain's length is
                // odd: in rustc's lint, a negation that is itself negated
                // does not negate its operand (`-(-128i8)` is out of range).
                if op == UnaryOp::Neg {
                    let mut operand = inner;
                    while let Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: next,
                    } = self.body.exprs[operand]
                    {
                        operand = next;
                    }
                    if let Expr::Literal(Literal::Int { .. }) = self.body.exprs[operand]
                        && let Some(entry) =
                            self.int_literals.iter_mut().find(|(e, ..)| *e == operand)
                    {
                        entry.2 = !entry.2;
                    }
                }
                let kind = self.kind(ty);
                let ok = match (op, self.class(ty)) {
                    (_, Class::Error) => true,
                    (UnaryOp::Not, Class::Integer | Class::Bool) => true,
                    (UnaryOp::Neg, Class::Float) => true,
                    (UnaryOp::Neg, Class::Integer) => match kind {
                        TyKind::Uint(_) => false,
                        // Unknown signedness: checked once types are final.
                        TyKind::Infer(_) => {
                            self.deferred_negations.push(expr);
                            true
                        }
                        _ => true,
                    },
                    (_, Class::Unknown) => {
                        self.annotations_needed(inner);
                        return self.cx.interner.error();
                    }
                    (_, Class::NonPrimitive) => {
                        let (lang, method) = match op {
                            UnaryOp::Neg => ("neg", "neg"),
                            _ => ("not", "not"),
                        };
                        return self
                            .overloaded_call(expr, lang, method, ty, None)
                            .unwrap_or_else(|| self.cx.interner.error());
                    }
                    _ => false,
                };
                if !ok {
                    self.cannot_apply_unary(expr, op, ty);
                    return self.cx.interner.error();
                }
                ty
            }
        }
    }

    pub fn cannot_apply_unary(&mut self, expr: ExprId, op: UnaryOp, ty: Ty) {
        let symbol = if op == UnaryOp::Neg { "-" } else { "!" };
        let range = self.expr_range(expr);
        let message = format!(
            "cannot apply unary operator `{symbol}` to type `{}`",
            self.display(ty)
        );
        self.error(range, Code::Operator, message);
    }

    pub fn check_binary(
        &mut self,
        expr: ExprId,
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
        expected: Expectation,
    ) -> Ty {
        match op {
            BinaryOp::Logic(_) => {
                let bool_ty = self.cx.interner.bool();
                self.check_expr_coercible(lhs, bool_ty);
                // The right operand may not run, so it does not make the
                // whole expression diverge.
                let diverges = self.diverges;
                self.check_expr_coercible(rhs, bool_ty);
                self.diverges = diverges;
                bool_ty
            }
            BinaryOp::Arith(op) => self.check_arith(expr, op, lhs, rhs, expected),
            BinaryOp::Cmp(op) => self.check_comparison(expr, op, lhs, rhs),
        }
    }

    fn check_arith(
        &mut self,
        expr: ExprId,
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
        expected: Expectation,
    ) -> Ty {
        let is_shift = matches!(op, ArithOp::Shl | ArithOp::Shr);
        let lhs_ty = self.check_expr_with(
            lhs,
            if is_shift {
                expected
            } else {
                Expectation::None
            },
        );
        let rhs_hint = if is_shift {
            Expectation::None
        } else {
            Expectation::Has(lhs_ty)
        };
        let rhs_ty = self.check_expr_with(rhs, rhs_hint);
        self.builtin_arith(expr, op, lhs, lhs_ty, rhs, rhs_ty, false)
    }

    /// The result type of `lhs op rhs` (or `lhs op= rhs`, with `assign`):
    /// the built-in operator on primitive types, the trait's otherwise.
    #[allow(clippy::too_many_arguments)]
    fn builtin_arith(
        &mut self,
        expr: ExprId,
        op: ArithOp,
        lhs: ExprId,
        lhs_ty: Ty,
        rhs: ExprId,
        rhs_ty: Ty,
        assign: bool,
    ) -> Ty {
        let (lhs_class, rhs_class) = (self.class(lhs_ty), self.class(rhs_ty));
        match (lhs_class, rhs_class) {
            (Class::Error, _) | (_, Class::Error) => return self.cx.interner.error(),
            (Class::Unknown, _) => {
                self.annotations_needed(lhs);
                return self.cx.interner.error();
            }
            (Class::NonPrimitive, _) | (_, Class::NonPrimitive) => {
                let (lang, method) = op_trait(op, assign);
                if assign {
                    let adjustment = self.results.adjustments.entry(lhs).or_default();
                    adjustment.borrow = Some(AutoBorrow::Ref(bluing_ty::ty::Mutability::Mut));
                    adjustment.two_phase = true;
                }
                return self
                    .overloaded_call(expr, &lang, &method, lhs_ty, Some(rhs_ty))
                    .unwrap_or_else(|| self.cx.interner.error());
            }
            (_, Class::Unknown) => {
                self.annotations_needed(rhs);
                return self.cx.interner.error();
            }
            _ => {}
        }
        let ok = match op {
            // Shifts take any integer types on both sides.
            ArithOp::Shl | ArithOp::Shr => {
                lhs_class == Class::Integer && rhs_class == Class::Integer
            }
            ArithOp::BitAnd | ArithOp::BitOr | ArithOp::BitXor => {
                matches!(lhs_class, Class::Integer | Class::Bool) && lhs_class == rhs_class
            }
            _ => matches!(lhs_class, Class::Integer | Class::Float) && lhs_class == rhs_class,
        };
        if !ok {
            let range = self.expr_range(expr);
            let message = format!(
                "cannot apply `{}` to `{}` and `{}`",
                op_symbol(op),
                self.display(lhs_ty),
                self.display(rhs_ty)
            );
            self.error(range, Code::Operator, message);
            return self.cx.interner.error();
        }
        if !matches!(op, ArithOp::Shl | ArithOp::Shr) {
            let range = self.expr_range(rhs);
            self.demand_eq(range, lhs_ty, rhs_ty);
        }
        lhs_ty
    }

    fn check_comparison(&mut self, expr: ExprId, op: CmpOp, lhs: ExprId, rhs: ExprId) -> Ty {
        let lhs_ty = self.check_expr(lhs);
        let rhs_ty = self.check_expr_with(rhs, Expectation::Has(lhs_ty));
        let bool_ty = self.cx.interner.bool();
        let (class, rhs_class) = (self.class(lhs_ty), self.class(rhs_ty));
        // Scalars compare with the built-in operators: numbers, `bool`,
        // `char`, raw and function pointers.
        let scalar = |fcx: &mut Self, class: Class, ty: Ty| match class {
            Class::Integer | Class::Float | Class::Bool => true,
            Class::OtherPrimitive => matches!(fcx.kind(ty), TyKind::Char),
            Class::NonPrimitive => matches!(fcx.kind(ty), TyKind::RawPtr(..) | TyKind::FnPtr(_)),
            _ => false,
        };
        match class {
            Class::Error => {}
            Class::Unknown => self.annotations_needed(lhs),
            _ if rhs_class == Class::Error => {}
            _ if scalar(self, class, lhs_ty) && scalar(self, rhs_class, rhs_ty) => {
                let range = self.expr_range(rhs);
                self.demand_eq(range, lhs_ty, rhs_ty);
            }
            _ => {
                let (lang, method) = match op {
                    CmpOp::Eq => ("eq", "eq"),
                    CmpOp::Ne => ("eq", "ne"),
                    CmpOp::Lt => ("partial_ord", "lt"),
                    CmpOp::Le => ("partial_ord", "le"),
                    CmpOp::Gt => ("partial_ord", "gt"),
                    CmpOp::Ge => ("partial_ord", "ge"),
                };
                for operand in [lhs, rhs] {
                    self.results.adjustments.entry(operand).or_default().borrow =
                        Some(AutoBorrow::Ref(bluing_ty::ty::Mutability::Not));
                }
                self.overloaded_call(expr, lang, method, lhs_ty, Some(rhs_ty));
            }
        }
        bool_ty
    }

    pub fn check_compound_assign(
        &mut self,
        expr: ExprId,
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Ty {
        self.check_place(lhs);
        let lhs_ty = self.check_expr(lhs);
        let is_shift = matches!(op, ArithOp::Shl | ArithOp::Shr);
        let rhs_hint = if is_shift {
            Expectation::None
        } else {
            Expectation::Has(lhs_ty)
        };
        let rhs_ty = self.check_expr_with(rhs, rhs_hint);
        self.builtin_arith(expr, op, lhs, lhs_ty, rhs, rhs_ty, true);
        self.mark_mutable_place(lhs);
        self.cx.interner.unit()
    }

    pub fn check_assign(&mut self, lhs: ExprId, rhs: ExprId) -> Ty {
        self.check_place(lhs);
        let lhs_ty = self.check_expr(lhs);
        self.mark_mutable_place(lhs);
        self.check_expr_coercible(rhs, lhs_ty);
        self.cx.interner.unit()
    }

    /// Reports an assignment target that is not a place expression.
    fn check_place(&mut self, expr: ExprId) {
        if !self.is_syntactic_place(expr) {
            let range = self.expr_range(expr);
            self.error(
                range,
                Code::Place,
                "invalid left-hand side of assignment: this is not a place",
            );
        }
    }

    /// Whether `expr` is written as a place: a variable, a static, a field,
    /// an index or a dereference.
    pub fn is_syntactic_place(&self, expr: ExprId) -> bool {
        match &self.body.exprs[expr] {
            Expr::Path(PathExpr::Local(_)) => true,
            Expr::Path(PathExpr::Item(path)) => matches!(
                self.body
                    .path_res(path)
                    .map(|res| (res.base, res.unresolved_segments)),
                Some((Res::Def(DefId::Static(_)), 0)) | Some((Res::Error, _)) | None
            ),
            Expr::Field { .. }
            | Expr::Index { .. }
            | Expr::Unary {
                op: UnaryOp::Deref, ..
            }
            | Expr::Missing => true,
            _ => false,
        }
    }

    pub fn check_index(&mut self, expr: ExprId, base: ExprId, index: ExprId) -> Ty {
        let base_ty = self.check_expr(base);
        let range = self.expr_range(expr);
        let steps = self.autoderef(base_ty, range);
        let index_ty = self.check_expr(index);
        for (count, step) in steps.iter().enumerate() {
            match self.kind(step.ty) {
                TyKind::Array(element, _) | TyKind::Slice(element) => {
                    self.apply_autoderef(base, &steps, count, range);
                    let usize_ty = self.cx.interner.usize();
                    let index_range = self.expr_range(index);
                    self.demand_eq(index_range, usize_ty, index_ty);
                    return element;
                }
                TyKind::Error => return step.ty,
                TyKind::Infer(InferTy::Ty(_)) => {
                    self.annotations_needed(base);
                    return self.cx.interner.error();
                }
                TyKind::Adt(..) | TyKind::Param(_) | TyKind::Alias(_) => {
                    if let Some(output) = self.overloaded_index(expr, base, &steps, count, index_ty)
                    {
                        return output;
                    }
                }
                _ => {}
            }
        }
        let message = format!(
            "cannot index into a value of type `{}`",
            self.display(base_ty)
        );
        self.error(range, Code::Operator, message);
        self.cx.interner.error()
    }
}

/// The trait (by lang item) and method an arithmetic or bitwise operator
/// calls, or its compound assignment with `assign`.
fn op_trait(op: ArithOp, assign: bool) -> (String, String) {
    let name = match op {
        ArithOp::Add => "add",
        ArithOp::Sub => "sub",
        ArithOp::Mul => "mul",
        ArithOp::Div => "div",
        ArithOp::Rem => "rem",
        ArithOp::BitAnd => "bitand",
        ArithOp::BitOr => "bitor",
        ArithOp::BitXor => "bitxor",
        ArithOp::Shl => "shl",
        ArithOp::Shr => "shr",
    };
    if assign {
        (format!("{name}_assign"), format!("{name}_assign"))
    } else {
        (name.to_owned(), name.to_owned())
    }
}

fn op_symbol(op: ArithOp) -> &'static str {
    match op {
        ArithOp::Add => "+",
        ArithOp::Sub => "-",
        ArithOp::Mul => "*",
        ArithOp::Div => "/",
        ArithOp::Rem => "%",
        ArithOp::BitAnd => "&",
        ArithOp::BitOr => "|",
        ArithOp::BitXor => "^",
        ArithOp::Shl => "<<",
        ArithOp::Shr => ">>",
    }
}
