//! Binary and unary operators on scalars, as rustc's interpreter computes
//! them: integers wrap (the `WithOverflow` forms also say whether they
//! overflowed), shifts take their amount modulo the width, and a float
//! operation that gives NaN gives the preferred NaN.

use bluing_ty::ty::{FloatTy, IntTy, Interner, Ty, TyKind, UintTy};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::operand::Op;
use super::util::{mask, sign_extend};
use super::value::{Immediate, Scalar};
use crate::mir::{BinOp, UnOp};

impl Interp<'_, '_, '_> {
    pub fn binary_op(&mut self, op: BinOp, left: &Op, right: &Op) -> EvalResult<Immediate> {
        let left_ty = left.ty();
        let right_ty = right.ty();
        let l = self.read_scalar(left)?;
        let r = self.read_scalar(right)?;
        let kind = self.ev.cx.interner.kind(left_ty).clone();
        match kind {
            TyKind::Bool => {
                let (l, r) = (self.scalar_to_bits(l)? != 0, self.scalar_to_bits(r)? != 0);
                Ok(Immediate::Scalar(Scalar::from_bool(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => !l & r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l & !r,
                    BinOp::Ge => l >= r,
                    BinOp::BitAnd => l & r,
                    BinOp::BitOr => l | r,
                    BinOp::BitXor => l ^ r,
                    other => unreachable!("{other:?} on bool"),
                })))
            }
            TyKind::Char => {
                let (l, r) = (self.scalar_to_bits(l)?, self.scalar_to_bits(r)?);
                Ok(Immediate::Scalar(Scalar::from_bool(compare(op, l.cmp(&r)))))
            }
            TyKind::Float(float) => {
                let (l, r) = (self.scalar_to_bits(l)?, self.scalar_to_bits(r)?);
                Ok(Immediate::Scalar(float_op(op, float, l, r)))
            }
            TyKind::Int(_) | TyKind::Uint(_) => {
                let (l, r) = (self.scalar_to_bits(l)?, self.scalar_to_bits(r)?);
                let size = self.layout_of(left_ty)?.size;
                let signed = matches!(kind, TyKind::Int(_));
                let right_signed = matches!(self.ev.cx.interner.kind(right_ty), TyKind::Int(_));
                let right_size = self.layout_of(right_ty)?.size;
                int_op(op, l, r, size, signed, right_size, right_signed)
            }
            // Comparing or offsetting raw pointers cannot be done at
            // compile time.
            _ => Err(EvalError::PointerArithmetic),
        }
    }

    pub fn unary_op(&mut self, op: UnOp, operand: &Op) -> EvalResult<Immediate> {
        let ty = operand.ty();
        if op == UnOp::PtrMetadata {
            return match self.read_immediate(operand)? {
                Immediate::ScalarPair(_, len) => Ok(Immediate::Scalar(len)),
                Immediate::Scalar(_) => Ok(Immediate::Uninit),
                Immediate::Uninit => Err(EvalError::UninitData),
            };
        }
        let value = self.read_scalar(operand)?;
        let bits = self.scalar_to_bits(value)?;
        let kind = self.ev.cx.interner.kind(ty).clone();
        let size = self.layout_of(ty)?.size;
        let result = match (op, kind) {
            (UnOp::Not, TyKind::Bool) => Scalar::from_bool(bits == 0),
            (UnOp::Not, _) => Scalar::from_uint(!bits, size),
            (UnOp::Neg, TyKind::Float(FloatTy::F32)) => {
                Scalar::from_uint(u128::from((bits as u32) ^ 0x8000_0000), 4)
            }
            (UnOp::Neg, TyKind::Float(FloatTy::F64)) => {
                Scalar::from_uint(u128::from((bits as u64) ^ (1 << 63)), 8)
            }
            (UnOp::Neg, _) => Scalar::from_int(sign_extend(bits, size).wrapping_neg(), size),
            (UnOp::PtrMetadata, _) => unreachable!("handled above"),
        };
        Ok(Immediate::Scalar(result))
    }
}

fn compare(op: BinOp, ordering: std::cmp::Ordering) -> bool {
    use std::cmp::Ordering::*;
    match op {
        BinOp::Eq => ordering == Equal,
        BinOp::Ne => ordering != Equal,
        BinOp::Lt => ordering == Less,
        BinOp::Le => ordering != Greater,
        BinOp::Gt => ordering == Greater,
        BinOp::Ge => ordering != Less,
        other => unreachable!("{other:?} is not a comparison"),
    }
}

/// An operation on integers of `size` bytes (the shift amount, `r`, may be
/// of another integer type).
fn int_op(
    op: BinOp,
    l: u128,
    r: u128,
    size: u64,
    signed: bool,
    right_size: u64,
    right_signed: bool,
) -> EvalResult<Immediate> {
    let bits = size * 8;
    let scalar = |value: u128| Scalar::from_uint(value, size);
    if matches!(op, BinOp::Shl | BinOp::Shr) {
        let amount = if right_signed {
            sign_extend(r, right_size).rem_euclid(i128::from(bits as u32)) as u32
        } else {
            (r % u128::from(bits)) as u32
        };
        let result = match (op, signed) {
            (BinOp::Shl, _) => l << amount,
            (_, true) => (sign_extend(l, size) >> amount) as u128,
            (_, false) => l >> amount,
        };
        return Ok(Immediate::Scalar(scalar(result)));
    }
    let with_overflow = matches!(
        op,
        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow
    );
    if signed {
        let (l, r) = (sign_extend(l, size), sign_extend(r, size));
        let min = i128::MIN >> (128 - bits);
        let compared = match op {
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                Some(compare(op, l.cmp(&r)))
            }
            _ => None,
        };
        if let Some(result) = compared {
            return Ok(Immediate::Scalar(Scalar::from_bool(result)));
        }
        let (result, overflow) = match op {
            BinOp::Div | BinOp::Rem if r == 0 => {
                return Err(EvalError::DivisionByZero(String::new()));
            }
            BinOp::Div | BinOp::Rem if l == min && r == -1 => {
                return Err(EvalError::Overflow {
                    op: if op == BinOp::Div { "/" } else { "%" },
                    lhs: String::new(),
                    rhs: String::new(),
                });
            }
            BinOp::Div => (l / r, false),
            BinOp::Rem => (l % r, false),
            BinOp::Add | BinOp::AddWithOverflow => l.overflowing_add(r),
            BinOp::Sub | BinOp::SubWithOverflow => l.overflowing_sub(r),
            BinOp::Mul | BinOp::MulWithOverflow => l.overflowing_mul(r),
            BinOp::BitAnd => (l & r, false),
            BinOp::BitOr => (l | r, false),
            BinOp::BitXor => (l ^ r, false),
            other => unreachable!("{other:?} on integers"),
        };
        let truncated = Scalar::from_int(result, size);
        let lossy = sign_extend(result as u128 & mask(size), size) != result;
        return Ok(pair(truncated, overflow || lossy, with_overflow));
    }
    let compared = match op {
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
            Some(compare(op, l.cmp(&r)))
        }
        _ => None,
    };
    if let Some(result) = compared {
        return Ok(Immediate::Scalar(Scalar::from_bool(result)));
    }
    let (result, overflow) = match op {
        BinOp::Div | BinOp::Rem if r == 0 => {
            return Err(EvalError::DivisionByZero(String::new()));
        }
        BinOp::Div => (l / r, false),
        BinOp::Rem => (l % r, false),
        BinOp::Add | BinOp::AddWithOverflow => l.overflowing_add(r),
        BinOp::Sub | BinOp::SubWithOverflow => l.overflowing_sub(r),
        BinOp::Mul | BinOp::MulWithOverflow => l.overflowing_mul(r),
        BinOp::BitAnd => (l & r, false),
        BinOp::BitOr => (l | r, false),
        BinOp::BitXor => (l ^ r, false),
        other => unreachable!("{other:?} on integers"),
    };
    let lossy = result & !mask(size) != 0;
    Ok(pair(scalar(result), overflow || lossy, with_overflow))
}

/// `value`, with whether it overflowed for a `WithOverflow` operation.
fn pair(value: Scalar, overflow: bool, with_overflow: bool) -> Immediate {
    if with_overflow {
        Immediate::ScalarPair(value, Scalar::from_bool(overflow))
    } else {
        Immediate::Scalar(value)
    }
}

/// An operation on floats, by their bits.
fn float_op(op: BinOp, float: FloatTy, l: u128, r: u128) -> Scalar {
    match float {
        FloatTy::F32 => {
            let (l, r) = (f32::from_bits(l as u32), f32::from_bits(r as u32));
            let value = match op {
                BinOp::Add => l + r,
                BinOp::Sub => l - r,
                BinOp::Mul => l * r,
                BinOp::Div => l / r,
                BinOp::Rem => l % r,
                _ => return Scalar::from_bool(float_compare(op, l.partial_cmp(&r))),
            };
            Scalar::from_uint(u128::from(preferred_nan_f32(value).to_bits()), 4)
        }
        FloatTy::F64 => {
            let (l, r) = (f64::from_bits(l as u64), f64::from_bits(r as u64));
            let value = match op {
                BinOp::Add => l + r,
                BinOp::Sub => l - r,
                BinOp::Mul => l * r,
                BinOp::Div => l / r,
                BinOp::Rem => l % r,
                _ => return Scalar::from_bool(float_compare(op, l.partial_cmp(&r))),
            };
            Scalar::from_uint(u128::from(preferred_nan_f64(value).to_bits()), 8)
        }
    }
}

fn float_compare(op: BinOp, ordering: Option<std::cmp::Ordering>) -> bool {
    match ordering {
        Some(ordering) => compare(op, ordering),
        // NaN is unordered: only `!=` holds.
        None => op == BinOp::Ne,
    }
}

/// A NaN result is the preferred NaN, as at compile time in rustc.
pub fn preferred_nan_f32(value: f32) -> f32 {
    if value.is_nan() { f32::NAN } else { value }
}

pub fn preferred_nan_f64(value: f64) -> f64 {
    if value.is_nan() { f64::NAN } else { value }
}

/// An integer as rustc prints one in messages: `u8::MAX`, `i32::MIN`,
/// `1_u8`, `-1_i32`.
pub fn int_text(interner: &Interner, ty: Ty, bits: u128) -> String {
    let (name, size, signed) = match interner.kind(ty) {
        TyKind::Int(int) => (int_name(*int), int_size(*int), true),
        TyKind::Uint(uint) => (uint_name(*uint), uint_size(*uint), false),
        TyKind::Bool => return (bits != 0).to_string(),
        TyKind::Char => {
            return char::from_u32(bits as u32)
                .map_or_else(|| bits.to_string(), |c| format!("{c:?}"));
        }
        _ => return bits.to_string(),
    };
    if signed {
        let value = sign_extend(bits, size);
        let max = i128::MAX >> (128 - size * 8);
        if value == max {
            format!("{name}::MAX")
        } else if value == -max - 1 {
            format!("{name}::MIN")
        } else {
            format!("{value}_{name}")
        }
    } else if bits == mask(size) {
        format!("{name}::MAX")
    } else {
        format!("{bits}_{name}")
    }
}

fn int_name(int: IntTy) -> &'static str {
    match int {
        IntTy::I8 => "i8",
        IntTy::I16 => "i16",
        IntTy::I32 => "i32",
        IntTy::I64 => "i64",
        IntTy::I128 => "i128",
        IntTy::Isize => "isize",
    }
}

fn uint_name(uint: UintTy) -> &'static str {
    match uint {
        UintTy::U8 => "u8",
        UintTy::U16 => "u16",
        UintTy::U32 => "u32",
        UintTy::U64 => "u64",
        UintTy::U128 => "u128",
        UintTy::Usize => "usize",
    }
}

fn int_size(int: IntTy) -> u64 {
    u64::from(bluing_ty::layout::int_bits(int)) / 8
}

fn uint_size(uint: UintTy) -> u64 {
    u64::from(bluing_ty::layout::uint_bits(uint)) / 8
}
