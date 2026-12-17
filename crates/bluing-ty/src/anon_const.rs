//! The constants written in types (array lengths, const arguments and
//! defaults) and repeat counts, as rustc lowers them: an anonymous
//! constant that is a const parameter's name is the parameter, one that is
//! a literal of the expected type its value, and any other is unevaluated
//! until normalizing evaluates it.

use bluing_base::{Code, FileId, TextRange};
use bluing_hir::AnonConstId;
use bluing_hir::body::{AnonConstKind, Body, BodyOwner, Expr, IntSuffix, Literal, UnaryOp};
use bluing_hir::hir::ConstExprPtr;
use bluing_hir::ra_ap_syntax::AstNode;

use crate::TyCx;
use crate::ty::{Const, IntTy, Ty, TyKind, UintTy};

/// Evaluates anonymous constants for normalizing types. Constant
/// evaluation (`bluing-mir`) implements it; it may type check and build
/// bodies to do it, as rustc's queries do.
pub trait ConstEval {
    /// The value of anonymous constant `id`: [`Const::Value`], or
    /// [`Const::Error`] if evaluating it failed (which was reported), or
    /// `Const::Unevaluated(id)` while it cannot be evaluated (it depends on
    /// generic parameters).
    fn eval_anon_const(&mut self, cx: &mut TyCx<'_>, id: AnonConstId) -> Const;
}

impl TyCx<'_> {
    /// Lowers the anonymous constant `expr`, of type `expected`.
    pub fn lower_const_expr(&mut self, expr: &ConstExprPtr, expected: Ty) -> Const {
        let root = self.files.get(expr.file).tree.syntax().clone();
        let range = expr.value.to_node(&root).syntax().text_range();
        self.lower_anon_const(expr.file, range, expected)
    }

    /// Lowers the anonymous constant written at `range` of `file`, of type
    /// `expected`, which becomes its type (rustc's `lower_const_arg`).
    pub fn lower_anon_const(&mut self, file: FileId, range: TextRange, expected: Ty) -> Const {
        let id = self
            .anon_consts
            .find(file, range)
            .expect("resolving found every anonymous constant");
        if let Some(param) = self.anon_consts[id].param {
            return Const::Param(crate::generics::param_index(self.hir, param));
        }
        self.anon_const_tys.insert(id, expected);
        match self.anon_const_literal(id, expected) {
            Some(Const::Value(bits)) => {
                self.anon_const_literals.insert(id, bits);
                Const::Value(bits)
            }
            _ => Const::Unevaluated(id),
        }
    }

    /// The value of anonymous constant `id`: its literal's, which lowering
    /// found (rustc evaluates such trivial constants without their MIR),
    /// or what evaluating it gives.
    pub fn anon_const_value(&mut self, consts: &mut dyn ConstEval, id: AnonConstId) -> Const {
        match self.anon_const_literals.get(&id) {
            Some(&bits) => Const::Value(bits),
            None => consts.eval_anon_const(self, id),
        }
    }

    /// The value of anonymous constant `id` if its body is a literal of
    /// type `expected`, maybe negated or in braces (rustc's
    /// `try_lower_anon_const_lit`); type checking its body checks the rest.
    fn anon_const_literal(&mut self, id: AnonConstId, expected: Ty) -> Option<Const> {
        let body = &self.bodies[&BodyOwner::AnonConst(id)];
        let mut root = &body.exprs[body.root];
        if let Expr::Block(block) = root
            && block.stmts.is_empty()
            && let Some(tail) = block.tail
        {
            root = &body.exprs[tail];
        }
        let (literal, negated) = match root {
            Expr::Literal(literal) => (literal, false),
            Expr::Unary {
                op: UnaryOp::Neg,
                expr,
            } => match &body.exprs[*expr] {
                Expr::Literal(literal) => (literal, true),
                _ => return None,
            },
            _ => return None,
        };
        let kind = self.interner.kind(expected).clone();
        // rustc's `const_lit_matches_ty`, for the types a constant in a type
        // can have.
        let matches = match (literal, &kind) {
            (
                Literal::Int {
                    suffix: Some(suffix),
                    ..
                },
                TyKind::Uint(ty),
            ) => !negated && suffix_ty(*suffix) == TyKind::Uint(*ty),
            (
                Literal::Int {
                    suffix: Some(suffix),
                    ..
                },
                TyKind::Int(ty),
            ) => suffix_ty(*suffix) == TyKind::Int(*ty),
            (Literal::Int { suffix: None, .. }, TyKind::Uint(_)) => !negated,
            (Literal::Int { suffix: None, .. }, TyKind::Int(_)) => true,
            (Literal::Byte(_), TyKind::Uint(UintTy::U8)) => true,
            (Literal::Bool(_), TyKind::Bool) | (Literal::Char(_), TyKind::Char) => true,
            _ => false,
        };
        if !matches {
            return None;
        }
        // rustc's `lit_to_const`: integers truncated to the type's width
        // (type checking reports one out of range).
        let bits = match *literal {
            Literal::Int { value, .. } => {
                let value = if negated { value.wrapping_neg() } else { value };
                let bits = match kind {
                    TyKind::Int(ty) => crate::layout::int_bits(ty),
                    TyKind::Uint(ty) => crate::layout::uint_bits(ty),
                    _ => unreachable!("an integer literal matches an integer type"),
                };
                if bits == 128 {
                    value
                } else {
                    value & ((1 << bits) - 1)
                }
            }
            Literal::Byte(byte) => u128::from(byte),
            Literal::Bool(value) => u128::from(value),
            Literal::Char(c) => u128::from(u32::from(c)),
            _ => unreachable!("only these literals match"),
        };
        Some(Const::Value(bits))
    }
}

impl TyCx<'_> {
    /// `ty`, what `Self` at `range` of `body` is, unless `body` is an
    /// anonymous constant that may not use generic parameters and `ty` has
    /// some (rustc's `forbid_generic` `Self`): then an error.
    pub fn self_ty_in(&mut self, body: &Body, file: FileId, range: TextRange, ty: Ty) -> Ty {
        let BodyOwner::AnonConst(id) = body.owner else {
            return ty;
        };
        let kind = self.anon_consts[id].kind;
        if kind == AnonConstKind::RepeatCount || !self.mentions_param_from(ty, 0) {
            return ty;
        }
        let message = match kind {
            AnonConstKind::Discriminant => {
                "generic `Self` types are not permitted in enum discriminant values"
            }
            _ => "generic `Self` types are currently not permitted in anonymous constants",
        };
        self.error(file, range, Code::NonConst, message);
        self.interner.error()
    }
}

/// The type an integer suffix names.
fn suffix_ty(suffix: IntSuffix) -> TyKind {
    match suffix {
        IntSuffix::I8 => TyKind::Int(IntTy::I8),
        IntSuffix::I16 => TyKind::Int(IntTy::I16),
        IntSuffix::I32 => TyKind::Int(IntTy::I32),
        IntSuffix::I64 => TyKind::Int(IntTy::I64),
        IntSuffix::I128 => TyKind::Int(IntTy::I128),
        IntSuffix::Isize => TyKind::Int(IntTy::Isize),
        IntSuffix::U8 => TyKind::Uint(UintTy::U8),
        IntSuffix::U16 => TyKind::Uint(UintTy::U16),
        IntSuffix::U32 => TyKind::Uint(UintTy::U32),
        IntSuffix::U64 => TyKind::Uint(UintTy::U64),
        IntSuffix::U128 => TyKind::Uint(UintTy::U128),
        IntSuffix::Usize => TyKind::Uint(UintTy::Usize),
    }
}
