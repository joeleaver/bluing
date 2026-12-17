//! `u128_div_rem`: `compiler-builtins`' trifecta division
//! (`int/specialized_div_rem/trifecta.rs`, as `int/specialized_div_rem/
//! mod.rs` instantiates it on wasm: `n_h = 32`, `$uH = u32`, `$uX = u64`,
//! `$uD = u128`, the half division `u64_by_u64_div_rem` being wasm's
//! `i64.div_u` and `i64.rem_u`). It gives the quotient and the remainder.
//! Each branch returns as the source's does; `zero_div_fn` is
//! `unreachable` (code divides only after asserting the divisor is not
//! zero).

use super::asm::{Asm, Pair};
use crate::abi::ValType;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// `n_h`, and `n`, the bits of a `$uX`.
const N_H: i32 = 32;
const N: i32 = 64;

/// Pushes `a <= b`, `a` and `b` `i32` locals (`u32`s).
fn le_u32(asm: &mut Asm, a: u32, b: u32) {
    asm.push([
        Instr::LocalGet(a),
        Instr::LocalGet(b),
        Instr::Num(Num::I32LeU),
    ]);
}

/// `$half_division(duo, div)` of two `i64` locals: the quotient and the
/// remainder, in new locals.
fn half_division(asm: &mut Asm, duo: u32, div: u32) -> (u32, u32) {
    asm.push([
        Instr::LocalGet(duo),
        Instr::LocalGet(div),
        Instr::Num(Num::I64DivU),
    ]);
    let quo = asm.pop_i64();
    asm.push([
        Instr::LocalGet(duo),
        Instr::LocalGet(div),
        Instr::Num(Num::I64RemU),
    ]);
    let rem = asm.pop_i64();
    (quo, rem)
}

/// `(x >> shift) as $uX`, `shift` an `i32` local, in a new local.
fn shr_to_u64(asm: &mut Asm, x: Pair, shift: u32) -> u32 {
    let shifted = asm.pair();
    asm.lshr(shifted, x, shift);
    shifted.lo
}

/// `n - lz` for an `i32` local `lz`, in a new local.
fn n_less(asm: &mut Asm, n: i32, lz: u32) -> u32 {
    asm.push([
        Instr::I32Const(n),
        Instr::LocalGet(lz),
        Instr::Num(Num::I32Sub),
    ]);
    asm.pop_i32()
}

/// `carrying_mul_add(lhs, mul, add)` of `i64` locals (`carrying_mul` if
/// `add` is `None`): the low and high halves of `lhs * mul + add`, in new
/// locals.
fn carrying_mul_add(asm: &mut Asm, lhs: u32, mul: u32, add: Option<u32>) -> (u32, u32) {
    let lhs = asm.widen(lhs);
    let mul = asm.widen(mul);
    let tmp = asm.pair();
    asm.mul(tmp, lhs, mul);
    if let Some(add) = add {
        let add = asm.widen(add);
        asm.add(tmp, tmp, add);
    }
    (tmp.lo, tmp.hi)
}

/// The two possibility algorithm's product: `tmp = quo * div` from
/// `carrying_mul` and `carrying_mul_add`, and the latter's overflow.
fn two_possibility_tmp(asm: &mut Asm, quo: u32, div: Pair) -> (Pair, u32) {
    let (tmp_lo, carry) = carrying_mul_add(asm, quo, div.lo, None);
    let (tmp_hi, overflow) = carrying_mul_add(asm, quo, div.hi, Some(carry));
    (
        Pair {
            lo: tmp_lo,
            hi: tmp_hi,
        },
        overflow,
    )
}

/// Returns `(quo, duo.wrapping_add(div).wrapping_sub(tmp))`.
fn return_corrected(asm: &mut Asm, quo: Pair, duo: Pair, div: Pair, tmp: Pair) {
    let rem = asm.pair();
    asm.add(rem, duo, div);
    asm.sub(rem, rem, tmp);
    asm.ret(&[quo, rem]);
}

pub(super) fn u128_div_rem(asm: &mut Asm) {
    let duo = Asm::param_pair(0);
    let div = Asm::param_pair(2);
    let zero = asm.zero();
    let one = asm.local(ValType::I64);
    asm.push([Instr::I64Const(1), Instr::LocalSet(one)]);

    // `if div == 0 { zero_div_fn() }`
    asm.is_zero(div);
    asm.if_then(|asm| asm.push([Instr::Unreachable]));

    asm.leading_zeros(div);
    let div_lz = asm.pop_i32();
    asm.leading_zeros(duo);
    let duo_lz = asm.pop_i32();

    // Quotient is 0 or 1 branch.
    le_u32(asm, div_lz, duo_lz);
    asm.if_then(|asm| {
        // `if duo >= div { (1, duo - div) } else { (0, duo) }`
        asm.lt_u(duo, div);
        asm.if_then(|asm| asm.ret(&[Pair { lo: zero, hi: zero }, duo]));
        let rem = asm.pair();
        asm.sub(rem, duo, div);
        asm.ret(&[Pair { lo: one, hi: zero }, rem]);
    });

    // Smaller division branch: `duo_lz >= n`.
    asm.push([
        Instr::LocalGet(duo_lz),
        Instr::I32Const(N),
        Instr::Num(Num::I32GeU),
    ]);
    asm.if_then(|asm| {
        let (quo, rem) = half_division(asm, duo.lo, div.lo);
        asm.ret(&[Pair { lo: quo, hi: zero }, Pair { lo: rem, hi: zero }]);
    });

    // Short division branch: `div_lz >= n + n_h`.
    asm.push([
        Instr::LocalGet(div_lz),
        Instr::I32Const(N + N_H),
        Instr::Num(Num::I32GeU),
    ]);
    asm.if_then(|asm| short_division(asm, duo, div));

    // `lz_diff = div_lz - duo_lz`; `mul` or `mul - 1` branch: `lz_diff <
    // n_h`.
    asm.push([
        Instr::LocalGet(div_lz),
        Instr::LocalGet(duo_lz),
        Instr::Num(Num::I32Sub),
        Instr::I32Const(N_H),
        Instr::Num(Num::I32LtU),
    ]);
    asm.if_then(|asm| {
        let shift = n_less(asm, N, duo_lz);
        let duo_sig_n = shr_to_u64(asm, duo, shift);
        let div_sig_n = shr_to_u64(asm, div, shift);
        let (quo, _) = half_division(asm, duo_sig_n, div_sig_n);
        let (tmp, overflow) = two_possibility_tmp(asm, quo, div);
        // `if (overflow != 0) || (duo < tmp)`
        asm.push([
            Instr::LocalGet(overflow),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
        ]);
        asm.lt_u(duo, tmp);
        asm.push([Instr::Num(Num::I32Or)]);
        asm.if_then(|asm| {
            asm.push([
                Instr::LocalGet(quo),
                Instr::I64Const(1),
                Instr::Num(Num::I64Sub),
            ]);
            let quo_less = asm.pop_i64();
            return_corrected(
                asm,
                Pair {
                    lo: quo_less,
                    hi: zero,
                },
                duo,
                div,
                tmp,
            );
        });
        let rem = asm.pair();
        asm.sub(rem, duo, tmp);
        asm.ret(&[Pair { lo: quo, hi: zero }, rem]);
    });

    undersubtracting(asm, duo, div, div_lz, duo_lz);
}

/// The short division branch: `1 <= div < 2^n_h`, three half divisions.
fn short_division(asm: &mut Asm, duo: Pair, div: Pair) {
    let mask = |asm: &mut Asm| asm.push([Instr::I64Const(0xFFFF_FFFF), Instr::Num(Num::I64And)]);
    // `duo_hi = (duo >> n) as $uX`, `div_0 = div as $uH as $uX`
    let duo_hi = duo.hi;
    asm.push([Instr::LocalGet(div.lo)]);
    mask(asm);
    let div_0 = asm.pop_i64();
    let (quo_hi, rem_3) = half_division(asm, duo_hi, div_0);
    // `duo_mid = ((duo >> n_h) as $uH as $uX) | (rem_3 << n_h)`
    asm.push([
        Instr::LocalGet(duo.lo),
        Instr::I64Const(i64::from(N_H)),
        Instr::Num(Num::I64ShrU),
        Instr::LocalGet(rem_3),
        Instr::I64Const(i64::from(N_H)),
        Instr::Num(Num::I64Shl),
        Instr::Num(Num::I64Or),
    ]);
    let duo_mid = asm.pop_i64();
    let (quo_1, rem_2) = half_division(asm, duo_mid, div_0);
    // `duo_lo = (duo as $uH as $uX) | (rem_2 << n_h)`
    asm.push([Instr::LocalGet(duo.lo)]);
    mask(asm);
    asm.push([
        Instr::LocalGet(rem_2),
        Instr::I64Const(i64::from(N_H)),
        Instr::Num(Num::I64Shl),
        Instr::Num(Num::I64Or),
    ]);
    let duo_lo = asm.pop_i64();
    let (quo_0, rem_1) = half_division(asm, duo_lo, div_0);
    // `(quo_0 as $uD) | ((quo_1 as $uD) << n_h) | ((quo_hi as $uD) << n)`
    asm.push([
        Instr::LocalGet(quo_0),
        Instr::LocalGet(quo_1),
        Instr::I64Const(i64::from(N_H)),
        Instr::Num(Num::I64Shl),
        Instr::Num(Num::I64Or),
        Instr::LocalGet(quo_1),
        Instr::I64Const(i64::from(N - N_H)),
        Instr::Num(Num::I64ShrU),
        Instr::LocalGet(quo_hi),
        Instr::Num(Num::I64Or),
        Instr::LocalGet(rem_1),
        Instr::I64Const(0),
        Instr::Return,
    ]);
}

/// The undersubtracting long division algorithm, its loop never left but
/// by returning.
fn undersubtracting(asm: &mut Asm, duo: Pair, div: Pair, div_lz: u32, duo_lz: u32) {
    let zero = asm.zero();
    // `duo` is a parameter, so `let mut duo = duo` is itself.
    let quo = asm.pair();
    // `div_extra = (n + n_h) - div_lz`
    let div_extra = n_less(asm, N + N_H, div_lz);
    // `div_sig_n_h = (div >> div_extra) as $uH`;
    // `div_sig_n_h_add1 = (div_sig_n_h as $uX) + 1`
    let div_sig = shr_to_u64(asm, div, div_extra);
    asm.push([
        Instr::LocalGet(div_sig),
        Instr::I64Const(0xFFFF_FFFF),
        Instr::Num(Num::I64And),
        Instr::I64Const(1),
        Instr::Num(Num::I64Add),
    ]);
    let div_sig_n_h_add1 = asm.pop_i64();

    asm.push([Instr::Loop(BlockType::Empty)]);
    let duo_extra = n_less(asm, N, duo_lz);
    let duo_sig_n = shr_to_u64(asm, duo, duo_extra);
    // `if div_extra <= duo_extra`
    le_u32(asm, div_extra, duo_extra);
    asm.push([Instr::If(BlockType::Empty)]);
    {
        // Undersubtracting long division step.
        let (quo_part, _) = half_division(asm, duo_sig_n, div_sig_n_h_add1);
        let quo_part = asm.widen(quo_part);
        asm.push([
            Instr::LocalGet(duo_extra),
            Instr::LocalGet(div_extra),
            Instr::Num(Num::I32Sub),
        ]);
        let extra_shl = asm.pop_i32();
        // `quo += quo_part << extra_shl`
        let part = asm.pair();
        asm.shl(part, quo_part, extra_shl);
        asm.add(quo, quo, part);
        // `duo -= div.wrapping_mul(quo_part) << extra_shl`
        let product = asm.pair();
        asm.mul(product, div, quo_part);
        asm.shl(product, product, extra_shl);
        asm.sub(duo, duo, product);
    }
    asm.push([Instr::Else]);
    {
        // Two possibility algorithm.
        let shift = n_less(asm, N, duo_lz);
        let duo_sig_n = shr_to_u64(asm, duo, shift);
        let div_sig_n = shr_to_u64(asm, div, shift);
        let (quo_part, _) = half_division(asm, duo_sig_n, div_sig_n);
        let (tmp, _) = two_possibility_tmp(asm, quo_part, div);
        asm.lt_u(duo, tmp);
        asm.if_then(|asm| {
            // `quo + ((quo_part - 1) as $uD)`
            asm.push([
                Instr::LocalGet(quo_part),
                Instr::I64Const(1),
                Instr::Num(Num::I64Sub),
            ]);
            let less = asm.pop_i64();
            let total = asm.pair();
            asm.add(total, quo, Pair { lo: less, hi: zero });
            return_corrected(asm, total, duo, div, tmp);
        });
        let total = asm.pair();
        asm.add(
            total,
            quo,
            Pair {
                lo: quo_part,
                hi: zero,
            },
        );
        let rem = asm.pair();
        asm.sub(rem, duo, tmp);
        asm.ret(&[total, rem]);
    }
    asm.push([Instr::End]);

    asm.leading_zeros(duo);
    asm.push([Instr::LocalSet(duo_lz)]);
    // `if div_lz <= duo_lz`: quotient can have 0 or 1 added to it.
    le_u32(asm, div_lz, duo_lz);
    asm.if_then(|asm| {
        // `if div <= duo { (quo + 1, duo - div) } else { (quo, duo) }`
        asm.lt_u(duo, div);
        asm.if_then(|asm| asm.ret(&[quo, duo]));
        let one = asm.local(ValType::I64);
        asm.push([Instr::I64Const(1), Instr::LocalSet(one)]);
        let total = asm.pair();
        asm.add(total, quo, Pair { lo: one, hi: zero });
        let rem = asm.pair();
        asm.sub(rem, duo, div);
        asm.ret(&[total, rem]);
    });
    // `if n <= duo_lz`: simple division and addition.
    asm.push([
        Instr::I32Const(N),
        Instr::LocalGet(duo_lz),
        Instr::Num(Num::I32LeU),
    ]);
    asm.if_then(|asm| {
        let (q, r) = half_division(asm, duo.lo, div.lo);
        let total = asm.pair();
        asm.add(total, quo, Pair { lo: q, hi: zero });
        asm.ret(&[total, Pair { lo: r, hi: zero }]);
    });
    asm.push([Instr::Br(0), Instr::End, Instr::Unreachable]);
}
