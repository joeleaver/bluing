//! Expressions that are constants.

use bluing_hir::body::Literal;
use bluing_ty::layout::{int_bits, uint_bits};
use bluing_ty::ty::{Const, FloatTy, TyKind};

use crate::build::Builder;
use crate::mir::{Constant, ConstantValue};
use crate::thir::{ExprId, ExprKind};

impl Builder<'_, '_> {
    /// The constant expression `expr` is.
    pub(in crate::build) fn as_constant(&mut self, expr_id: ExprId) -> Constant {
        let expr = &self.thir.exprs[expr_id];
        let ty = expr.ty;
        let value = match &expr.kind {
            &ExprKind::Scope { value, .. } => return self.as_constant(value),
            ExprKind::Literal { lit, neg } => literal_value(lit, *neg, self.cx.interner.kind(ty)),
            &ExprKind::NonHirLiteral { bits } => ConstantValue::Scalar(bits),
            ExprKind::ZstLiteral => ConstantValue::ZeroSized,
            &ExprKind::NamedConst { def, substs } => ConstantValue::Unevaluated { def, substs },
            &ExprKind::ConstParam { param } => {
                let index = bluing_ty::generics::param_index(self.cx.hir, param);
                ConstantValue::Ty(Const::Param(index))
            }
            &ExprKind::StaticRef { id } => ConstantValue::StaticRef(id),
            other => unreachable!("{other:?} is not a constant"),
        };
        Constant { ty, value }
    }
}

/// The value of literal `lit` of type `kind`, negated if `neg`.
fn literal_value(lit: &Literal, neg: bool, kind: &TyKind) -> ConstantValue {
    let truncate = |value: u128, bits: u32| {
        if bits == 128 {
            value
        } else {
            value & ((1 << bits) - 1)
        }
    };
    let scalar = match (lit, kind) {
        (Literal::Str(s), TyKind::Ref(..)) => return ConstantValue::Str(s.clone()),
        (Literal::ByteStr(bytes), TyKind::Ref(..)) => return ConstantValue::ByteStr(bytes.clone()),
        (Literal::Byte(byte), TyKind::Uint(_)) => u128::from(*byte),
        (Literal::Int { value, .. }, TyKind::Uint(uint)) if !neg => {
            truncate(*value, uint_bits(*uint))
        }
        (Literal::Int { value, .. }, TyKind::Int(int)) => {
            let value = if neg { value.wrapping_neg() } else { *value };
            truncate(value, int_bits(*int))
        }
        (Literal::Float { text, .. }, TyKind::Float(FloatTy::F32)) => {
            let value: f32 = text.parse().expect("type checking checked the literal");
            u128::from(if neg { -value } else { value }.to_bits())
        }
        (Literal::Float { text, .. }, TyKind::Float(FloatTy::F64)) => {
            let value: f64 = text.parse().expect("type checking checked the literal");
            u128::from(if neg { -value } else { value }.to_bits())
        }
        (Literal::Bool(value), TyKind::Bool) => u128::from(*value),
        (Literal::Char(c), TyKind::Char) => u128::from(u32::from(*c)),
        (lit, kind) => unreachable!("a literal {lit:?} of type {kind:?}"),
    };
    ConstantValue::Scalar(scalar)
}
