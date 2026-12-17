//! The integers `libm`'s `fmod` computes with, for one float type: `U`,
//! `F::Int` (`u32` in an `i32`, or `u64` in an `i64`), and `D`, its
//! double (`u64` in an `i64`, or `u128` in a [`Pair`]). `D`'s product
//! and division are, for `u128`, the `__multi3`, `__udivti3` and
//! `__umodti3` ports, as on wasm32.

use bluing_ty::ty::FloatTy;

use super::Builtin;
use super::asm::{Asm, Pair};
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

#[derive(Clone, Copy, Debug)]
pub(super) struct Ints {
    /// `U` is `u64` (for `f64`), not `u32`.
    pub wide: bool,
}

/// A `D` value.
#[derive(Clone, Copy, Debug)]
pub(super) enum Double {
    /// A `u64`, `u32`'s double.
    Narrow(u32),
    /// A `u128`.
    Wide(Pair),
}

impl Ints {
    pub fn of(ty: FloatTy) -> Ints {
        Ints {
            wide: ty == FloatTy::F64,
        }
    }

    /// `U::BITS`
    pub fn bits(self) -> u32 {
        if self.wide { 64 } else { 32 }
    }

    /// `F::SIG_BITS`
    pub fn sig_bits(self) -> u32 {
        if self.wide { 52 } else { 23 }
    }

    /// `F::EXP_MASK`
    pub fn exp_mask(self) -> u64 {
        let exp_bits = if self.wide { 11 } else { 8 };
        ((1 << exp_bits) - 1) << self.sig_bits()
    }

    pub fn ty(self) -> ValType {
        if self.wide {
            ValType::I64
        } else {
            ValType::I32
        }
    }

    /// The `U` form of an operation.
    pub fn num(self, narrow: Num, wide: Num) -> Instr {
        Instr::Num(if self.wide { wide } else { narrow })
    }

    /// A `U` constant.
    pub fn int(self, value: u64) -> Instr {
        if self.wide {
            Instr::I64Const(value as i64)
        } else {
            Instr::I32Const(value as u32 as i32)
        }
    }

    /// Pops a `U` into a new local.
    pub fn pop(self, asm: &mut Asm) -> u32 {
        let local = asm.local(self.ty());
        asm.push([Instr::LocalSet(local)]);
        local
    }

    /// Pushes the `u32` (`i32`) local `amount` as a shift amount of `U`.
    pub fn amount(self, asm: &mut Asm, amount: u32) {
        asm.push([Instr::LocalGet(amount)]);
        if self.wide {
            asm.push([Instr::Num(Num::I64ExtendI32U)]);
        }
    }

    /// `x.widen()`, the `U` local `x`.
    pub fn widen(self, asm: &mut Asm, x: u32) -> Double {
        if self.wide {
            Double::Wide(asm.widen(x))
        } else {
            asm.push([Instr::LocalGet(x), Instr::Num(Num::I64ExtendI32U)]);
            Double::Narrow(asm.pop_i64())
        }
    }

    /// `x.widen_hi()`: the `U` local `x` as `D`'s high half.
    pub fn widen_hi(self, asm: &mut Asm, x: u32) -> Double {
        if self.wide {
            Double::Wide(Pair {
                lo: asm.zero(),
                hi: x,
            })
        } else {
            asm.push([
                Instr::LocalGet(x),
                Instr::Num(Num::I64ExtendI32U),
                Instr::I64Const(32),
                Instr::Num(Num::I64Shl),
            ]);
            Double::Narrow(asm.pop_i64())
        }
    }

    /// `D::from_lo_hi(lo, hi)` of `U` locals: the double they halve.
    pub fn double_of(self, asm: &mut Asm, lo: u32, hi: u32) -> Double {
        if self.wide {
            Double::Wide(Pair { lo, hi })
        } else {
            asm.push([
                Instr::LocalGet(lo),
                Instr::Num(Num::I64ExtendI32U),
                Instr::LocalGet(hi),
                Instr::Num(Num::I64ExtendI32U),
                Instr::I64Const(32),
                Instr::Num(Num::I64Shl),
                Instr::Num(Num::I64Or),
            ]);
            Double::Narrow(asm.pop_i64())
        }
    }

    /// `a.widen_mul(b)` of `U` locals.
    pub fn widen_mul(self, asm: &mut Asm, a: u32, b: u32) -> Double {
        let (a, b) = (self.widen(asm, a), self.widen(asm, b));
        match (a, b) {
            (Double::Wide(a), Double::Wide(b)) => {
                let product = asm.pair();
                asm.mul(product, a, b);
                Double::Wide(product)
            }
            (Double::Narrow(a), Double::Narrow(b)) => {
                asm.push([
                    Instr::LocalGet(a),
                    Instr::LocalGet(b),
                    Instr::Num(Num::I64Mul),
                ]);
                Double::Narrow(asm.pop_i64())
            }
            _ => unreachable!("one width"),
        }
    }

    /// `a + b`, wrapping, in new locals.
    pub fn add(self, asm: &mut Asm, a: Double, b: Double) -> Double {
        match (a, b) {
            (Double::Wide(a), Double::Wide(b)) => {
                let sum = asm.pair();
                asm.add(sum, a, b);
                Double::Wide(sum)
            }
            (Double::Narrow(a), Double::Narrow(b)) => {
                asm.push([
                    Instr::LocalGet(a),
                    Instr::LocalGet(b),
                    Instr::Num(Num::I64Add),
                ]);
                Double::Narrow(asm.pop_i64())
            }
            _ => unreachable!("one width"),
        }
    }

    /// `d << k`, `k` an `i32` local below `D::BITS`, in new locals.
    pub fn shl(self, asm: &mut Asm, d: Double, k: u32) -> Double {
        match d {
            Double::Wide(d) => {
                let shifted = asm.pair();
                asm.shl(shifted, d, k);
                Double::Wide(shifted)
            }
            Double::Narrow(d) => {
                asm.push([
                    Instr::LocalGet(d),
                    Instr::LocalGet(k),
                    Instr::Num(Num::I64ExtendI32U),
                    Instr::Num(Num::I64Shl),
                ]);
                Double::Narrow(asm.pop_i64())
            }
        }
    }

    /// `d.lo()` and `d.hi()`, in new `U` locals.
    pub fn lo_hi(self, asm: &mut Asm, d: Double) -> (u32, u32) {
        match d {
            Double::Wide(d) => (d.lo, d.hi),
            Double::Narrow(d) => {
                asm.push([Instr::LocalGet(d), Instr::Num(Num::I32WrapI64)]);
                let lo = self.pop(asm);
                asm.push([
                    Instr::LocalGet(d),
                    Instr::I64Const(32),
                    Instr::Num(Num::I64ShrU),
                    Instr::Num(Num::I32WrapI64),
                ]);
                let hi = self.pop(asm);
                (lo, hi)
            }
        }
    }

    /// `d.checked_narrowing_div_rem(n)`, unwrapped: the quotient and the
    /// remainder of `d` by the `U` local `n`, in new `U` locals; `d.hi() <
    /// n`, or `unwrap` panics (aborting).
    pub fn narrowing_div_rem(self, asm: &mut Asm, d: Double, n: u32) -> (u32, u32) {
        let (_, hi) = self.lo_hi(asm, d);
        asm.push([
            Instr::LocalGet(hi),
            Instr::LocalGet(n),
            self.num(Num::I32GeU, Num::I64GeU),
        ]);
        asm.if_then(|asm| asm.push([Instr::Unreachable]));
        // `(self / n.widen()).cast()`, `(self % n.widen()).cast()`
        let divisor = self.widen(asm, n);
        let [quo, rem] = [
            (Builtin::Udivti3, Num::I64DivU),
            (Builtin::Umodti3, Num::I64RemU),
        ]
        .map(|(builtin, num)| {
            match (d, divisor) {
                (Double::Wide(d), Double::Wide(divisor)) => {
                    asm.get(d);
                    asm.get(divisor);
                    asm.call(builtin);
                    asm.push([Instr::Drop]);
                }
                (Double::Narrow(d), Double::Narrow(divisor)) => {
                    asm.push([
                        Instr::LocalGet(d),
                        Instr::LocalGet(divisor),
                        Instr::Num(num),
                        Instr::Num(Num::I32WrapI64),
                    ]);
                }
                _ => unreachable!("one width"),
            }
            self.pop(asm)
        });
        (quo, rem)
    }
}
