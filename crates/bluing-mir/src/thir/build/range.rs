//! Range patterns, as rustc's `lower_pattern_range`: a range that matches
//! nothing is an error, and `x..=x` is the constant `x`.

use std::cmp::Ordering;

use bluing_base::{Code, TextRange};
use bluing_hir::body::{Expr as HirExpr, ExprId as HirExprId, Literal, UnaryOp};
use bluing_ty::layout;
use bluing_ty::ty::{FloatTy, Ty, TyKind};

use super::Builder;
use crate::thir::{ConstValue, PatKind};

/// A bound of a range of some type, as a value that orders as the type's
/// values do; a missing bound is the type's minimum or maximum.
#[derive(PartialEq, PartialOrd)]
enum Key {
    Signed(i128),
    Unsigned(u128),
    Float(f64),
}

impl Builder<'_, '_> {
    pub(super) fn range_pat(
        &mut self,
        range: TextRange,
        ty: Ty,
        lo_expr: Option<HirExprId>,
        hi_expr: Option<HirExprId>,
        inclusive: bool,
    ) -> PatKind {
        // Each bound is a constant pattern, or had an error.
        let endpoint = |this: &mut Self, expr: Option<HirExprId>| match expr {
            Some(expr) => match this.lower_pat_expr(expr, ty, range) {
                PatKind::Constant { value } => Some(Some(value)),
                PatKind::Error => None,
                other => unreachable!("a range bound {other:?}"),
            },
            None => Some(None),
        };
        let (Some(lo), Some(hi)) = (endpoint(self, lo_expr), endpoint(self, hi_expr)) else {
            return PatKind::Error;
        };
        let kind = self.cx.interner.kind(ty).clone();
        let cmp = key(&kind, lo.as_ref(), false).partial_cmp(&key(&kind, hi.as_ref(), true));
        // `x..` includes the maximum.
        match (inclusive || hi.is_none(), cmp) {
            (_, Some(Ordering::Less)) => PatKind::Range { lo, hi, inclusive },
            (true, Some(Ordering::Equal)) => match (lo, hi) {
                // `x..=x` matches `x` alone.
                (Some(value), Some(_)) => PatKind::Constant { value },
                // `..=MIN` or `MAX..`.
                (lo, hi) => PatKind::Range { lo, hi, inclusive },
            },
            _ => {
                // An overflowing literal says better why.
                for expr in [lo_expr, hi_expr].into_iter().flatten() {
                    if self.literal_overflows(expr, &kind) {
                        let message = format!("literal out of range for `{}`", self.display(ty));
                        return self.error(self.body.expr_ranges[expr], Code::Overflow, message);
                    }
                }
                let message = match (inclusive, lo_expr) {
                    (true, _) => {
                        "lower bound for range pattern must be less than or equal to upper bound"
                    }
                    (false, None) => {
                        "exclusive upper bound for a range bound cannot be the minimum"
                    }
                    (false, Some(_)) => {
                        "lower bound for range pattern must be less than upper bound"
                    }
                };
                self.error(range, Code::Pattern, message)
            }
        }
    }

    /// Whether `expr` is an integer literal (or negated one) outside the
    /// values of `kind` (rustc's `error_on_literal_overflow`).
    fn literal_overflows(&self, expr: HirExprId, kind: &TyKind) -> bool {
        let body = self.body;
        let (literal, negated) = match &body.exprs[expr] {
            HirExpr::Literal(literal) => (literal, false),
            HirExpr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => match &body.exprs[*inner] {
                HirExpr::Literal(literal) => (literal, true),
                _ => return false,
            },
            _ => return false,
        };
        let &Literal::Int { value, .. } = literal else {
            return false;
        };
        let max = match *kind {
            TyKind::Int(int) => u128::MAX >> (129 - layout::int_bits(int)),
            TyKind::Uint(uint) => u128::MAX >> (128 - layout::uint_bits(uint)),
            _ => return false,
        };
        // The magnitude of the minimum is one more than the maximum.
        match negated {
            true => value > max.saturating_add(1),
            false => value > max,
        }
    }
}

/// The value a range bound of type `kind` orders by: `is_end` says whether a
/// missing bound is the start (the minimum) or the end (the maximum).
fn key(kind: &TyKind, bound: Option<&ConstValue>, is_end: bool) -> Key {
    match (kind, bound) {
        (&TyKind::Int(int), bound) => {
            let bits = layout::int_bits(int);
            let shift = 128 - bits;
            Key::Signed(match bound {
                Some(ConstValue::Int(value)) => ((value << shift) as i128) >> shift,
                _ if is_end => i128::MAX >> shift,
                _ => i128::MIN >> shift,
            })
        }
        (&TyKind::Uint(uint), bound) => Key::Unsigned(match bound {
            Some(ConstValue::Int(value)) => *value,
            _ if is_end => u128::MAX >> (128 - layout::uint_bits(uint)),
            _ => 0,
        }),
        (TyKind::Char, bound) => Key::Unsigned(match bound {
            Some(ConstValue::Char(c)) => u32::from(*c).into(),
            _ if is_end => u32::from(char::MAX).into(),
            _ => 0,
        }),
        (&TyKind::Float(float), bound) => Key::Float(match bound {
            Some(&ConstValue::Float(bits)) => match float {
                FloatTy::F32 => f32::from_bits(bits as u32).into(),
                FloatTy::F64 => f64::from_bits(bits as u64),
            },
            _ if is_end => f64::INFINITY,
            _ => f64::NEG_INFINITY,
        }),
        (kind, bound) => unreachable!("a range bound {bound:?} of type {kind:?}"),
    }
}
