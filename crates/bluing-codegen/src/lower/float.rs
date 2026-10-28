//! Operators and casts on floats, as wasm's instructions compute them:
//! IEEE 754 arithmetic rounding to nearest, comparisons false on NaN but
//! for `!=`, negation flipping the sign. A cast to an integer saturates
//! (NaN gives 0), as Rust's `as` does; one from an integer, or between
//! floats, rounds to nearest. `%`, and casts to and from 128-bit integers,
//! call the builtins rustc's wasm32 code calls (`builtins/fmod.rs`,
//! `builtins/conv.rs`).

use bluing_mir::mir::{BinOp, CastKind, Operand};
use bluing_ty::ty::{FloatTy, Ty, TyKind};

use super::Unsupported;
use super::builtins::Builtin;
use super::function::FunctionCx;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::{Num, TruncSat};

/// The `f32` form of an operation if `float` is one, else the `f64` form.
fn num(float: FloatTy, f32: Num, f64: Num) -> Instr {
    Instr::Num(match float {
        FloatTy::F32 => f32,
        FloatTy::F64 => f64,
    })
}

impl FunctionCx<'_, '_, '_> {
    /// The float type `ty` is, if it is one.
    pub(super) fn float_of(&mut self, ty: Ty) -> Option<FloatTy> {
        match *self.ev.cx.interner.kind(ty) {
            TyKind::Float(float) => Some(float),
            _ => None,
        }
    }

    pub(super) fn push_float_binary(
        &mut self,
        op: BinOp,
        float: FloatTy,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        let instr = match op {
            BinOp::Add => num(float, Num::F32Add, Num::F64Add),
            BinOp::Sub => num(float, Num::F32Sub, Num::F64Sub),
            BinOp::Mul => num(float, Num::F32Mul, Num::F64Mul),
            BinOp::Div => num(float, Num::F32Div, Num::F64Div),
            BinOp::Eq => num(float, Num::F32Eq, Num::F64Eq),
            BinOp::Ne => num(float, Num::F32Ne, Num::F64Ne),
            BinOp::Lt => num(float, Num::F32Lt, Num::F64Lt),
            BinOp::Le => num(float, Num::F32Le, Num::F64Le),
            BinOp::Gt => num(float, Num::F32Gt, Num::F64Gt),
            BinOp::Ge => num(float, Num::F32Ge, Num::F64Ge),
            BinOp::Rem => {
                self.push_operand(lhs)?;
                self.push_operand(rhs)?;
                let index = self.functions.builtin(Builtin::Fmod(float));
                self.code.push(Instr::Call(index));
                return Ok(());
            }
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::AddWithOverflow
            | BinOp::SubWithOverflow
            | BinOp::MulWithOverflow => unreachable!("`{op:?}` is not an operator on floats"),
        };
        self.push_operand(lhs)?;
        self.push_operand(rhs)?;
        self.code.push(instr);
        Ok(())
    }

    pub(super) fn push_float_neg(
        &mut self,
        float: FloatTy,
        operand: &Operand,
    ) -> Result<(), Unsupported> {
        self.push_operand(operand)?;
        self.code.push(num(float, Num::F32Neg, Num::F64Neg));
        Ok(())
    }

    /// A cast from an integer to a float, a float to an integer, or a float
    /// to a float.
    pub(super) fn push_float_cast(
        &mut self,
        kind: CastKind,
        operand: &Operand,
        target: Ty,
    ) -> Result<(), Unsupported> {
        let source_ty = self.operand_ty(operand);
        match kind {
            CastKind::IntToFloat => {
                let source = self.int_of(source_ty)?;
                let target = self.float_of(target).expect("a cast to a float");
                if source.size == 16 {
                    self.push_operand(operand)?;
                    let builtin = if source.signed {
                        Builtin::Floatti(target)
                    } else {
                        Builtin::Floatunti(target)
                    };
                    let index = self.functions.builtin(builtin);
                    self.code.push(Instr::Call(index));
                    return Ok(());
                }
                self.push_operand(operand)?;
                // A narrow integer is extended in its `i32` already.
                let instr = match (target, source.wide(), source.signed) {
                    (FloatTy::F32, false, true) => Num::F32ConvertI32S,
                    (FloatTy::F32, false, false) => Num::F32ConvertI32U,
                    (FloatTy::F32, true, true) => Num::F32ConvertI64S,
                    (FloatTy::F32, true, false) => Num::F32ConvertI64U,
                    (FloatTy::F64, false, true) => Num::F64ConvertI32S,
                    (FloatTy::F64, false, false) => Num::F64ConvertI32U,
                    (FloatTy::F64, true, true) => Num::F64ConvertI64S,
                    (FloatTy::F64, true, false) => Num::F64ConvertI64U,
                };
                self.code.push(Instr::Num(instr));
            }
            CastKind::FloatToInt => {
                let source = self.float_of(source_ty).expect("a cast from a float");
                let target = self.int_of(target)?;
                if target.size == 16 {
                    return self.push_float_to_wide(source, target.signed, operand);
                }
                self.push_operand(operand)?;
                let f64 = source == FloatTy::F64;
                if target.size < 4 {
                    // Saturating to `i32` first, then to the width.
                    self.code.push(Instr::TruncSat(if f64 {
                        TruncSat::I32F64S
                    } else {
                        TruncSat::I32F32S
                    }));
                    let bits = target.size * 8;
                    let (min, max) = if target.signed {
                        (-(1i32 << (bits - 1)), (1i32 << (bits - 1)) - 1)
                    } else {
                        (0, (1i32 << bits) - 1)
                    };
                    self.push_clamp(min, max);
                } else {
                    let op = match (target.wide(), f64, target.signed) {
                        (false, false, true) => TruncSat::I32F32S,
                        (false, false, false) => TruncSat::I32F32U,
                        (false, true, true) => TruncSat::I32F64S,
                        (false, true, false) => TruncSat::I32F64U,
                        (true, false, true) => TruncSat::I64F32S,
                        (true, false, false) => TruncSat::I64F32U,
                        (true, true, true) => TruncSat::I64F64S,
                        (true, true, false) => TruncSat::I64F64U,
                    };
                    self.code.push(Instr::TruncSat(op));
                }
            }
            CastKind::FloatToFloat => {
                let source = self.float_of(source_ty).expect("a cast from a float");
                let target = self.float_of(target).expect("a cast to a float");
                self.push_operand(operand)?;
                match (source, target) {
                    (FloatTy::F32, FloatTy::F64) => self.code.push(Instr::Num(Num::F64PromoteF32)),
                    (FloatTy::F64, FloatTy::F32) => self.code.push(Instr::Num(Num::F32DemoteF64)),
                    _ => {}
                }
            }
            _ => unreachable!("`{kind:?}` is not a float cast"),
        }
        Ok(())
    }

    /// A float `as` a 128-bit integer, as LLVM lowers the saturating cast
    /// on wasm32: the builtin's result, chosen by selects that saturate
    /// (the builtin saturates already, so they keep its result).
    fn push_float_to_wide(
        &mut self,
        float: FloatTy,
        signed: bool,
        operand: &Operand,
    ) -> Result<(), Unsupported> {
        let f64 = float == FloatTy::F64;
        let value = self.new_local(if f64 { ValType::F64 } else { ValType::F32 });
        self.push_operand(operand)?;
        self.code.push(Instr::LocalTee(value));
        let builtin = if signed {
            Builtin::Fixti(float)
        } else {
            Builtin::Fixunsti(float)
        };
        let index = self.functions.builtin(builtin);
        self.code.push(Instr::Call(index));
        let [lo, hi] = [(); 2].map(|()| self.new_local(ValType::I64));
        self.code.extend([Instr::LocalSet(hi), Instr::LocalSet(lo)]);
        // The bounds: below, `-2^127` (signed) or 0; above, the largest
        // float below 2^127 (signed) or 2^128.
        let (low, high) = match (f64, signed) {
            (true, true) => (
                Instr::F64Const((1 << 63) | ((1023 + 127) << 52)),
                Instr::F64Const(((1023 + 126) << 52) | ((1 << 52) - 1)),
            ),
            (true, false) => (
                Instr::F64Const(0),
                Instr::F64Const(((1023 + 127) << 52) | ((1 << 52) - 1)),
            ),
            (false, true) => (
                Instr::F32Const((1 << 31) | ((127 + 127) << 23)),
                Instr::F32Const(((127 + 126) << 23) | ((1 << 23) - 1)),
            ),
            (false, false) => (
                Instr::F32Const(0),
                Instr::F32Const(((127 + 127) << 23) | ((1 << 23) - 1)),
            ),
        };
        let (ge, gt, ne) = if f64 {
            (Num::F64Ge, Num::F64Gt, Num::F64Ne)
        } else {
            (Num::F32Ge, Num::F32Gt, Num::F32Ne)
        };
        let (min_hi, max_hi) = if signed {
            (i64::MIN, i64::MAX)
        } else {
            (0, -1)
        };
        for (half, min, max) in [(lo, 0, -1), (hi, min_hi, max_hi)] {
            // Signed: `f != f ? 0 : (f > high ? MAX : (f >= low ? result :
            // MIN))`; unsigned: `f > high ? MAX : (f >= 0 ? result : 0)`.
            if signed {
                self.code.push(Instr::I64Const(0));
            }
            self.code.extend([
                Instr::I64Const(max),
                Instr::LocalGet(half),
                Instr::I64Const(min),
                Instr::LocalGet(value),
                low.clone(),
                Instr::Num(ge),
                Instr::Select,
                Instr::LocalGet(value),
                high.clone(),
                Instr::Num(gt),
                Instr::Select,
            ]);
            if signed {
                self.code.extend([
                    Instr::LocalGet(value),
                    Instr::LocalGet(value),
                    Instr::Num(ne),
                    Instr::Select,
                ]);
            }
        }
        Ok(())
    }

    /// Clamps the `i32` on the stack to `min..=max`.
    fn push_clamp(&mut self, min: i32, max: i32) {
        let value = self.new_local(ValType::I32);
        self.code.push(Instr::LocalSet(value));
        for (bound, beyond) in [(max, Num::I32GtS), (min, Num::I32LtS)] {
            // The bound if the value is beyond it, else the value.
            self.code.extend([
                Instr::I32Const(bound),
                Instr::LocalGet(value),
                Instr::LocalGet(value),
                Instr::I32Const(bound),
                Instr::Num(beyond),
                Instr::Select,
                Instr::LocalSet(value),
            ]);
        }
        self.code.push(Instr::LocalGet(value));
    }
}
