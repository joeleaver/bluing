//! Literals and constants in patterns, as rustc's `lower_pat_expr` and
//! `const_to_pat`: each is a valtree (a literal's from `lit_to_const`, a
//! named constant's from evaluating it), which becomes the pattern that
//! matches what is equal to it.

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::body::{Expr as HirExpr, ExprId as HirExprId, Literal, PathExpr, UnaryOp};
use bluing_hir::resolve::Res;
use bluing_hir::{ConstId, DefId};
use bluing_ty::layout;
use bluing_ty::ty::{FloatTy, Substs, Ty, TyKind};
use bluing_typeck::{AssocValue, BodyEnv};

use super::Builder;
use crate::interpret::{EvalError, Evaluator, ValTree};
use crate::thir::{ConstValue, Pat, PatKind};

impl Builder<'_, '_> {
    /// The pattern a literal (or negated one) or path to a constant
    /// `expr` is, in a pattern of type `ty` at `range`.
    pub(super) fn lower_pat_expr(&mut self, expr: HirExprId, ty: Ty, range: TextRange) -> PatKind {
        let body = self.body;
        let (lit, neg) = match &body.exprs[expr] {
            HirExpr::Path(PathExpr::Item(path)) => {
                let (id, substs) = match self.results.assoc_values.get(expr) {
                    Some(&AssocValue::Const(id)) => (id, self.results.call_substs[expr]),
                    _ => match body.path_res(path).map(|res| res.base) {
                        Some(Res::Def(DefId::Const(id))) => (id, self.cx.interner.substs(vec![])),
                        other => unreachable!("a constant pattern resolved to {other:?}"),
                    },
                };
                return self.unevaluated_to_pat(id, substs, ty, body.expr_ranges[expr]);
            }
            HirExpr::Literal(lit) => (lit, false),
            HirExpr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => match &body.exprs[*inner] {
                HirExpr::Literal(lit) => (lit, true),
                other => unreachable!("a negated pattern literal {other:?}"),
            },
            other => unreachable!("a pattern expression {other:?}"),
        };
        let valtree = self.lit_to_valtree(lit, neg, ty);
        self.valtree_to_pat(ty, &valtree, range)
    }

    /// Constant `id` for `substs`, evaluated (rustc's
    /// `unevaluated_to_pat`). rustc then checks that its type implements
    /// `PartialEq`, which only a struct or enum may not: those are not
    /// supported yet ([`Builder::valtree_to_pat`]).
    fn unevaluated_to_pat(
        &mut self,
        id: ConstId,
        substs: Substs,
        ty: Ty,
        range: TextRange,
    ) -> PatKind {
        let env = BodyEnv::new(self.cx, self.owner);
        let at = (self.body.file, range);
        let valtree = Evaluator::with_env(self.cx, self.q, env).eval_const_valtree(id, substs, at);
        match valtree {
            Ok(Ok(valtree)) => self.valtree_to_pat(ty, &valtree, range),
            Err(EvalError::TooGeneric) => {
                let message = "constant pattern cannot depend on generic parameters";
                self.error(range, Code::Pattern, message)
            }
            // Reported where it failed; rustc does not repeat it here.
            Err(_) => PatKind::Error,
            Ok(Err(bad_ty)) => {
                let message = match self.cx.interner.kind(bad_ty) {
                    TyKind::FnPtr(..) | TyKind::RawPtr(..) => {
                        "function pointers and raw pointers not derived from integers in patterns behave unpredictably and should not be relied upon".to_owned()
                    }
                    _ => self.invalid_pattern(bad_ty),
                };
                self.error(range, Code::Pattern, message)
            }
        }
    }

    /// The pattern matching `valtree` of type `ty` (rustc's
    /// `valtree_to_pat`).
    fn valtree_to_pat(&mut self, ty: Ty, valtree: &ValTree, range: TextRange) -> PatKind {
        let elements = |this: &mut Self, element: Ty| -> Vec<Pat> {
            (valtree.to_branch().iter())
                .map(|valtree| this.valtree_subpattern(element, valtree, range))
                .collect()
        };
        match *self.cx.interner.kind(ty) {
            // Step 7.3.3 brings rustc's structural match checks.
            TyKind::Adt(..) | TyKind::Tuple(_) => {
                let message = format!(
                    "constants of type `{}` in patterns are not supported yet",
                    self.display(ty)
                );
                self.error(range, Code::NotYetSupported, message)
            }
            TyKind::Slice(element) => PatKind::Slice {
                prefix: elements(self, element),
                slice: None,
                suffix: Vec::new(),
            },
            TyKind::Array(element, _) => PatKind::Array {
                prefix: elements(self, element),
                slice: None,
                suffix: Vec::new(),
            },
            TyKind::Str => {
                let bytes = (valtree.to_branch().iter())
                    .map(|byte| byte.to_leaf() as u8)
                    .collect();
                let text = String::from_utf8(bytes).expect("a valid `str` is UTF-8");
                PatKind::Constant {
                    value: ConstValue::Str(text),
                }
            }
            // A reference's valtree is its pointee's. (Every pointee is
            // `str`, a slice or sized: Bluing has no other unsized types.)
            TyKind::Ref(_, pointee, _) => PatKind::Deref {
                subpattern: Box::new(self.valtree_subpattern(pointee, valtree, range)),
            },
            TyKind::Float(float) => {
                let bits = valtree.to_leaf();
                let is_nan = match float {
                    FloatTy::F32 => f32::from_bits(bits as u32).is_nan(),
                    FloatTy::F64 => f64::from_bits(bits as u64).is_nan(),
                };
                if is_nan {
                    return self.error(range, Code::Pattern, "cannot use NaN in patterns");
                }
                PatKind::Constant {
                    value: ConstValue::Float(bits),
                }
            }
            TyKind::Bool => PatKind::Constant {
                value: ConstValue::Bool(valtree.to_leaf() != 0),
            },
            TyKind::Char => PatKind::Constant {
                value: ConstValue::Char(
                    char::from_u32(valtree.to_leaf() as u32).expect("a valid `char`"),
                ),
            },
            TyKind::Int(_) | TyKind::Uint(_) => PatKind::Constant {
                value: ConstValue::Int(valtree.to_leaf()),
            },
            TyKind::RawPtr(..) => {
                let message = "constants of raw pointer types in patterns are not supported yet";
                self.error(range, Code::NotYetSupported, message)
            }
            _ => {
                let message = self.invalid_pattern(ty);
                self.error(range, Code::Pattern, message)
            }
        }
    }

    fn valtree_subpattern(&mut self, ty: Ty, valtree: &ValTree, range: TextRange) -> Pat {
        let kind = self.valtree_to_pat(ty, valtree, range);
        Pat { ty, range, kind }
    }

    /// rustc's `InvalidPattern`, for a value of type `ty`.
    fn invalid_pattern(&mut self, ty: Ty) -> String {
        let prefix = match self.cx.interner.kind(ty) {
            TyKind::FnDef(..) => "fn item",
            _ => "type",
        };
        format!("{prefix} `{}` cannot be used in patterns", self.display(ty))
    }

    /// The valtree of literal `lit` (negated if `neg`) in a pattern of
    /// type `ty` (rustc's `lit_to_const`): a string or byte string is its
    /// bytes, whatever reference it is matched through.
    fn lit_to_valtree(&mut self, lit: &Literal, neg: bool, ty: Ty) -> ValTree {
        let truncate = |value: u128, bits: u32| value & (u128::MAX >> (128 - bits));
        let bytes = |bytes: &[u8]| {
            ValTree::Branch(bytes.iter().map(|&b| ValTree::Leaf(b.into())).collect())
        };
        let leaf = match (lit, self.cx.interner.kind(ty)) {
            (Literal::Str(s), _) => return bytes(s.as_bytes()),
            (Literal::ByteStr(b), _) => return bytes(b),
            (Literal::Byte(byte), _) => u128::from(*byte),
            (Literal::Int { value, .. }, &TyKind::Uint(uint)) => {
                truncate(*value, layout::uint_bits(uint))
            }
            (Literal::Int { value, .. }, &TyKind::Int(int)) => {
                let value = if neg { value.wrapping_neg() } else { *value };
                truncate(value, layout::int_bits(int))
            }
            (Literal::Float { text, .. }, TyKind::Float(FloatTy::F32)) => {
                let value: f32 = text.parse().expect("type checking checked the literal");
                u128::from(if neg { -value } else { value }.to_bits())
            }
            (Literal::Float { text, .. }, TyKind::Float(FloatTy::F64)) => {
                let value: f64 = text.parse().expect("type checking checked the literal");
                u128::from(if neg { -value } else { value }.to_bits())
            }
            (Literal::Bool(value), _) => u128::from(*value),
            (Literal::Char(c), _) => u128::from(u32::from(*c)),
            (lit, kind) => unreachable!("a pattern literal {lit:?} of type {kind:?}"),
        };
        ValTree::Leaf(leaf)
    }

    pub(super) fn display(&self, ty: Ty) -> String {
        self.cx.display(ty, Some(&self.generics))
    }

    /// Reports an error in a pattern, which is then [`PatKind::Error`].
    pub(super) fn error(
        &mut self,
        range: TextRange,
        code: Code,
        message: impl Into<String>,
    ) -> PatKind {
        let diagnostic = Diagnostic::new(self.body.file, range, code, message);
        self.q.diagnostics.push(diagnostic);
        PatKind::Error
    }
}
