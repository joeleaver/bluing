//! `__multi3` and `__muloti4`: `compiler-builtins`' `int/mul.rs`
//! (`Mul::mul` for `i128`, `UMulo::mulo` for `u128` and
//! `i128_overflowing_mul`). `__muloti4` gives whether the product
//! overflowed as a third result, where the source writes it through a
//! pointer: builtins are called by Bluing's code only, which has the
//! value at hand.

use super::asm::{Asm, Pair};
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// The parameters: `a`, then `b`.
const A: u32 = 0;
const B: u32 = 2;

/// Pushes the low 32 bits of the `u64` in `x`, zero-widened (`x.lo()` as
/// an operand of `zero_widen_mul`).
fn low32(x: u32) -> [Instr; 3] {
    [
        Instr::LocalGet(x),
        Instr::I64Const(0xFFFF_FFFF),
        Instr::Num(Num::I64And),
    ]
}

/// Pushes the high 32 bits of the `u64` in `x`.
fn high32(x: u32) -> [Instr; 3] {
    [
        Instr::LocalGet(x),
        Instr::I64Const(32),
        Instr::Num(Num::I64ShrU),
    ]
}

/// `zero_widen_mul` of two 32-bit halves, into a new local: exact in an
/// `i64`.
fn widen_mul32(asm: &mut Asm, lhs: [Instr; 3], rhs: [Instr; 3]) -> u32 {
    asm.push(lhs);
    asm.push(rhs);
    asm.push([Instr::Num(Num::I64Mul)]);
    asm.pop_i64()
}

/// `__multi3(a, b)`: `a * b`, wrapping.
pub(super) fn multi3(asm: &mut Asm) {
    let (a, b) = (Asm::param_pair(A), Asm::param_pair(B));
    let lhs_lo = a.lo;
    let rhs_lo = b.lo;
    // Construct the widening multiplication using only 64-bit
    // multiplications.
    let tmp_0 = widen_mul32(asm, low32(lhs_lo), low32(rhs_lo));
    let tmp_1 = widen_mul32(asm, low32(lhs_lo), high32(rhs_lo));
    let tmp_2 = widen_mul32(asm, high32(lhs_lo), low32(rhs_lo));
    let tmp_3 = widen_mul32(asm, high32(lhs_lo), high32(rhs_lo));
    // Sum up all widening partials: `from_lo_hi(tmp_0, tmp_3)
    //     + (tmp_1.zero_widen() << 32) + (tmp_2.zero_widen() << 32)`.
    let mul = Pair {
        lo: tmp_0,
        hi: tmp_3,
    };
    for partial in [tmp_1, tmp_2] {
        let shifted = shifted_32(asm, partial);
        asm.add(mul, mul, shifted);
    }
    // Add the higher partials: `lhs_lo.wrapping_mul(rhs.hi()).widen_hi()`
    // and `self.hi().wrapping_mul(rhs_lo).widen_hi()`.
    for (x, y) in [(lhs_lo, b.hi), (a.hi, rhs_lo)] {
        asm.push([
            Instr::LocalGet(x),
            Instr::LocalGet(y),
            Instr::Num(Num::I64Mul),
        ]);
        let hi = asm.pop_i64();
        let zero = asm.zero();
        asm.add(mul, mul, Pair { lo: zero, hi });
    }
    asm.get(mul);
}

/// `x.zero_widen() << 32` for the `u64` in `x`, in new locals.
fn shifted_32(asm: &mut Asm, x: u32) -> Pair {
    asm.push([
        Instr::LocalGet(x),
        Instr::I64Const(32),
        Instr::Num(Num::I64Shl),
    ]);
    let lo = asm.pop_i64();
    asm.push(high32(x));
    let hi = asm.pop_i64();
    Pair { lo, hi }
}

/// `__muloti4(a, b)`: `i128_overflowing_mul(a, b)`, the product wrapping
/// and whether it overflowed.
pub(super) fn muloti4(asm: &mut Asm) {
    let (lhs, rhs) = (Asm::param_pair(A), Asm::param_pair(B));
    // `if lhs == 0 || rhs == 0 { return (0, false); }`
    asm.is_zero(lhs);
    asm.is_zero(rhs);
    asm.push([Instr::Num(Num::I32Or)]);
    asm.if_then(|asm| {
        asm.push([
            Instr::I64Const(0),
            Instr::I64Const(0),
            Instr::I32Const(0),
            Instr::Return,
        ]);
    });
    asm.is_negative(lhs);
    let lhs_neg = asm.pop_i32();
    asm.is_negative(rhs);
    let rhs_neg = asm.pop_i32();
    for (value, neg) in [(lhs, lhs_neg), (rhs, rhs_neg)] {
        asm.push([Instr::LocalGet(neg)]);
        asm.if_then(|asm| asm.neg(value, value));
    }
    asm.push([
        Instr::LocalGet(lhs_neg),
        Instr::LocalGet(rhs_neg),
        Instr::Num(Num::I32Ne),
    ]);
    let mul_neg = asm.pop_i32();
    let (mul, o) = umulo(asm, lhs, rhs);
    asm.push([Instr::LocalGet(mul_neg)]);
    asm.if_then(|asm| asm.neg(mul, mul));
    // `if (mul < 0) != mul_neg { (mul, true) } else { (mul, o) }`
    asm.get(mul);
    asm.push([Instr::I32Const(1), Instr::LocalGet(o)]);
    asm.is_negative(mul);
    asm.push([
        Instr::LocalGet(mul_neg),
        Instr::Num(Num::I32Ne),
        Instr::Select,
    ]);
}

/// `UMulo::mulo` for `u128`: `lhs * rhs` wrapping, in new locals, and
/// whether it overflowed, in a new `i32` local.
fn umulo(asm: &mut Asm, lhs: Pair, rhs: Pair) -> (Pair, u32) {
    let mul = asm.pair();
    let o = asm.local(ValType::I32);
    let hi_zero = |asm: &mut Asm, x: Pair| {
        asm.push([Instr::LocalGet(x.hi), Instr::Num(Num::I64Eqz)]);
    };
    // `match (self.hi().is_zero(), rhs.hi().is_zero())`, the arms in
    // order, each leaving `mul` and `o`, inside a block they leave.
    asm.push([Instr::Block(crate::wasm::instr::BlockType::Empty)]);
    // `(false, false)`: overflow is guaranteed.
    hi_zero(asm, lhs);
    hi_zero(asm, rhs);
    asm.push([Instr::Num(Num::I32Or), Instr::Num(Num::I32Eqz)]);
    asm.if_then(|asm| {
        asm.mul(mul, lhs, rhs);
        asm.push([Instr::I32Const(1), Instr::LocalSet(o), Instr::Br(1)]);
    });
    // `(true, false)` and `(false, true)`: the one with a high half is
    // `big`, the other `small`.
    for (small, big) in [(lhs, rhs), (rhs, lhs)] {
        hi_zero(asm, small);
        hi_zero(asm, big);
        asm.push([Instr::Num(Num::I32Eqz), Instr::Num(Num::I32And)]);
        asm.if_then(|asm| {
            // `mul_lo = small.lo().widen_mul(big.lo())`,
            // `mul_hi = small.lo().widen_mul(big.hi())`.
            let small_lo = asm.widen(small.lo);
            let big_lo = asm.widen(big.lo);
            let big_hi = asm.widen(big.hi);
            let mul_lo = asm.pair();
            asm.mul(mul_lo, small_lo, big_lo);
            let mul_hi = asm.pair();
            asm.mul(mul_hi, small_lo, big_hi);
            // `let (mul, o) = mul_lo.overflowing_add(mul_hi.lo().widen_hi())`
            let zero = asm.zero();
            asm.add(
                mul,
                mul_lo,
                Pair {
                    lo: zero,
                    hi: mul_hi.lo,
                },
            );
            asm.lt_u(mul, mul_lo);
            // `o || !mul_hi.hi().is_zero()`
            asm.push([
                Instr::LocalGet(mul_hi.hi),
                Instr::I64Const(0),
                Instr::Num(Num::I64Ne),
                Instr::Num(Num::I32Or),
                Instr::LocalSet(o),
                Instr::Br(1),
            ]);
        });
    }
    // `(true, true)`: overflow is guaranteed not to happen.
    let lhs_lo = asm.widen(lhs.lo);
    let rhs_lo = asm.widen(rhs.lo);
    asm.mul(mul, lhs_lo, rhs_lo);
    asm.push([Instr::I32Const(0), Instr::LocalSet(o), Instr::End]);
    (mul, o)
}
