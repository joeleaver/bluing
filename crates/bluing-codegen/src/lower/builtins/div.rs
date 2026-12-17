//! `__udivti3` and `__umodti3` (`compiler-builtins`' `int/udiv.rs`: the
//! quotient or the remainder of `u128_div_rem`) and `__divti3` and
//! `__modti3` (`int/sdiv.rs`'s `sdiv!` and `smod!`: the unsigned
//! operation on the magnitudes, negated as the signs say).

use super::Builtin;
use super::asm::Asm;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// The parameters: `n` (or `a`), then `d` (or `b`).
const A: u32 = 0;
const B: u32 = 2;

/// `u128_div_rem(n, d).0`
pub(super) fn udivti3(asm: &mut Asm) {
    asm.get(Asm::param_pair(A));
    asm.get(Asm::param_pair(B));
    asm.call(Builtin::U128DivRem);
    asm.push([Instr::Drop, Instr::Drop]);
}

/// `u128_div_rem(n, d).1`
pub(super) fn umodti3(asm: &mut Asm) {
    asm.get(Asm::param_pair(A));
    asm.get(Asm::param_pair(B));
    asm.call(Builtin::U128DivRem);
    let rem = asm.pair();
    asm.set(rem);
    asm.push([Instr::Drop, Instr::Drop]);
    asm.get(rem);
}

/// `sdiv!`'s function if `unsigned` is `__udivti3`, `smod!`'s if it is
/// `__umodti3`.
pub(super) fn signed(asm: &mut Asm, unsigned: Builtin) {
    let (a, b) = (Asm::param_pair(A), Asm::param_pair(B));
    asm.is_negative(a);
    let a_neg = asm.pop_i32();
    asm.is_negative(b);
    let b_neg = asm.pop_i32();
    for (value, neg) in [(a, a_neg), (b, b_neg)] {
        asm.push([Instr::LocalGet(neg)]);
        asm.if_then(|asm| asm.neg(value, value));
    }
    asm.get(a);
    asm.get(b);
    asm.call(unsigned);
    let t = asm.pair();
    asm.set(t);
    // `sdiv!`: `if a_neg != b_neg { t.wrapping_neg() } else { t }`;
    // `smod!`: `if a_neg { r.wrapping_neg() } else { r }`.
    match unsigned {
        Builtin::Udivti3 => asm.push([
            Instr::LocalGet(a_neg),
            Instr::LocalGet(b_neg),
            Instr::Num(Num::I32Ne),
        ]),
        Builtin::Umodti3 => asm.push([Instr::LocalGet(a_neg)]),
        _ => unreachable!("`{unsigned:?}` is not an unsigned division"),
    }
    asm.if_then(|asm| asm.neg(t, t));
    asm.get(t);
}
