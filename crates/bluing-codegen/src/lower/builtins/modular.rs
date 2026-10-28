//! `linear_mul_reduction`: `libm`'s `math/support/modular.rs`, the
//! remainder `(x << e) % y` with `Reducer`'s methods (`new`,
//! `word_reduce`, `shift_reduce`, `partial_remainder`) written where
//! they are called. Its `assert!`s abort, as they would.

use bluing_ty::ty::FloatTy;

use super::asm::Asm;
use super::fmod::checked_sub_or_self;
use super::ints::{Double, Ints};
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// `assert!(<condition on the stack>)`.
fn assert(asm: &mut Asm) {
    asm.push([Instr::Num(Num::I32Eqz)]);
    asm.if_then(|asm| asm.push([Instr::Unreachable]));
}

/// Copies `src` to `dst`, of one width.
fn assign(asm: &mut Asm, dst: Double, src: Double) {
    match (dst, src) {
        (Double::Narrow(dst), Double::Narrow(src)) => {
            asm.push([Instr::LocalGet(src), Instr::LocalSet(dst)]);
        }
        (Double::Wide(dst), Double::Wide(src)) => {
            asm.get(src);
            asm.set(dst);
        }
        _ => unreachable!("one width"),
    }
}

/// The state of a `Reducer`: `m`, `r` (`U` locals) and `_2xq` (a `D`).
struct Reducer {
    m: u32,
    r: u32,
    q2x: Double,
}

/// `linear_mul_reduction::<U>(x, e, y)`.
pub(super) fn linear_mul_reduction(asm: &mut Asm, ty: FloatTy) {
    let w = Ints::of(ty);
    let (x, e, y) = (0, 1, 2);
    let bits = u64::from(w.bits());
    let max = if w.wide {
        u64::MAX
    } else {
        u64::from(u32::MAX)
    };
    let u = |num32, num64| w.num(num32, num64);

    // `assert!(y <= U::MAX >> 2)`; `assert!(x < (y << 1))`
    asm.push([
        Instr::LocalGet(y),
        w.int(max >> 2),
        u(Num::I32LeU, Num::I64LeU),
    ]);
    assert(asm);
    asm.push([
        Instr::LocalGet(x),
        Instr::LocalGet(y),
        w.int(1),
        u(Num::I32Shl, Num::I64Shl),
        u(Num::I32LtU, Num::I64LtU),
    ]);
    assert(asm);

    // Power of two divisors: `if (y & (y - _1)).is_zero()`.
    asm.push([
        Instr::LocalGet(y),
        Instr::LocalGet(y),
        w.int(1),
        u(Num::I32Sub, Num::I64Sub),
        u(Num::I32And, Num::I64And),
        u(Num::I32Eqz, Num::I64Eqz),
    ]);
    asm.if_then(|asm| {
        // `if e < U::BITS { (x << e) & (y - _1) } else { _0 }`
        asm.push([
            Instr::LocalGet(e),
            Instr::I32Const(bits as i32),
            Instr::Num(Num::I32LtU),
        ]);
        asm.if_then(|asm| {
            asm.push([Instr::LocalGet(x)]);
            w.amount(asm, e);
            asm.push([
                u(Num::I32Shl, Num::I64Shl),
                Instr::LocalGet(y),
                w.int(1),
                u(Num::I32Sub, Num::I64Sub),
                u(Num::I32And, Num::I64And),
                Instr::Return,
            ]);
        });
        asm.push([w.int(0), Instr::Return]);
    });

    // `s = y.leading_zeros() - 2; e += s; y <<= s;`
    asm.push([Instr::LocalGet(y), u(Num::I32Clz, Num::I64Clz)]);
    if w.wide {
        asm.push([Instr::Num(Num::I32WrapI64)]);
    }
    asm.push([Instr::I32Const(2), Instr::Num(Num::I32Sub)]);
    let s = asm.pop_i32();
    asm.push([
        Instr::LocalGet(e),
        Instr::LocalGet(s),
        Instr::Num(Num::I32Add),
        Instr::LocalSet(e),
        Instr::LocalGet(y),
    ]);
    w.amount(asm, s);
    asm.push([u(Num::I32Shl, Num::I64Shl), Instr::LocalSet(y)]);

    let reducer = new(asm, w, x, y);
    // `while e >= U::BITS - 1 { m.word_reduce(); e -= U::BITS - 1; }`
    asm.push([
        Instr::Block(BlockType::Empty),
        Instr::Loop(BlockType::Empty),
        Instr::LocalGet(e),
        Instr::I32Const(bits as i32 - 1),
        Instr::Num(Num::I32LtU),
        Instr::BrIf(1),
    ]);
    word_reduce(asm, w, &reducer);
    asm.push([
        Instr::LocalGet(e),
        Instr::I32Const(bits as i32 - 1),
        Instr::Num(Num::I32Sub),
        Instr::LocalSet(e),
        Instr::Br(0),
        Instr::End,
        Instr::End,
    ]);
    shift_reduce(asm, w, &reducer, e);
    // `r = m.partial_remainder()`; `r.checked_sub(y).unwrap_or(r) >> s`
    let r = partial_remainder(asm, w, &reducer);
    checked_sub_or_self(asm, w, r, y);
    w.amount(asm, s);
    asm.push([u(Num::I32ShrU, Num::I64ShrU)]);
}

/// `Reducer::new(x, n)`.
fn new(asm: &mut Asm, w: Ints, x: u32, n: u32) -> Reducer {
    let bits = w.bits();
    let u = |num32, num64| w.num(num32, num64);
    // `assert!(n > (_1 << (U::BITS - 3)))`; `assert!(n < (_1 << (U::BITS -
    // 2)))`
    asm.push([
        Instr::LocalGet(n),
        w.int(1 << (bits - 3)),
        u(Num::I32GtU, Num::I64GtU),
    ]);
    assert(asm);
    asm.push([
        Instr::LocalGet(n),
        w.int(1 << (bits - 2)),
        u(Num::I32LtU, Num::I64LtU),
    ]);
    assert(asm);
    // `m = n << 1`; `assert!(x < m)`
    asm.push([Instr::LocalGet(n), w.int(1), u(Num::I32Shl, Num::I64Shl)]);
    let m = w.pop(asm);
    asm.push([
        Instr::LocalGet(x),
        Instr::LocalGet(m),
        u(Num::I32LtU, Num::I64LtU),
    ]);
    assert(asm);
    // `dividend = ((_1 << (U::BITS - 1)) - m).widen_hi()`;
    // `(f, r) = dividend.checked_narrowing_div_rem(m).unwrap()`
    asm.push([
        w.int(1 << (bits - 1)),
        Instr::LocalGet(m),
        u(Num::I32Sub, Num::I64Sub),
    ]);
    let top = w.pop(asm);
    let dividend = w.widen_hi(asm, top);
    let (f, r) = w.narrowing_div_rem(asm, dividend, m);
    // `_2x = x + x`; `_2xq = _2x.widen_hi() + _2x.widen_mul(f)`
    asm.push([
        Instr::LocalGet(x),
        Instr::LocalGet(x),
        u(Num::I32Add, Num::I64Add),
    ]);
    let x2 = w.pop(asm);
    let high = w.widen_hi(asm, x2);
    let product = w.widen_mul(asm, x2, f);
    let q2x = w.add(asm, high, product);
    Reducer { m, r, q2x }
}

/// `Reducer::partial_remainder`: `m.widen_mul(u + 2).hi()`, `u` being
/// `_2xq.hi()`, in a new `U` local.
fn partial_remainder(asm: &mut Asm, w: Ints, reducer: &Reducer) -> u32 {
    let (_, u) = w.lo_hi(asm, reducer.q2x);
    asm.push([
        Instr::LocalGet(u),
        w.int(2),
        w.num(Num::I32Add, Num::I64Add),
    ]);
    let u2 = w.pop(asm);
    let product = w.widen_mul(asm, reducer.m, u2);
    w.lo_hi(asm, product).1
}

/// `Reducer::shift_reduce(k)`, `k` an `i32` local.
fn shift_reduce(asm: &mut Asm, w: Ints, reducer: &Reducer, k: u32) {
    let bits = w.bits();
    let u = |num32, num64| w.num(num32, num64);
    // `assert!(k < U::BITS)`
    asm.push([
        Instr::LocalGet(k),
        Instr::I32Const(bits as i32),
        Instr::Num(Num::I32LtU),
    ]);
    assert(asm);
    // `a = self._2xq.hi() >> (U::BITS - 1 - k)`
    let (_, hi) = w.lo_hi(asm, reducer.q2x);
    asm.push([
        Instr::I32Const(bits as i32 - 1),
        Instr::LocalGet(k),
        Instr::Num(Num::I32Sub),
    ]);
    let amount = asm.pop_i32();
    asm.push([Instr::LocalGet(hi)]);
    w.amount(asm, amount);
    asm.push([u(Num::I32ShrU, Num::I64ShrU)]);
    let a = w.pop(asm);
    // `(low, high) = (self._2xq << k).lo_hi()`;
    // `b = U::D::from_lo_hi(low, high & (U::MAX >> 1))`
    let shifted = w.shl(asm, reducer.q2x, k);
    let (low, high) = w.lo_hi(asm, shifted);
    let max = if w.wide {
        u64::MAX
    } else {
        u64::from(u32::MAX)
    };
    asm.push([
        Instr::LocalGet(high),
        w.int(max >> 1),
        u(Num::I32And, Num::I64And),
    ]);
    let high = w.pop(asm);
    let b = w.double_of(asm, low, high);
    // `self._2xq = a.widen_mul(self.r) + b`
    let product = w.widen_mul(asm, a, reducer.r);
    let sum = w.add(asm, product, b);
    assign(asm, reducer.q2x, sum);
}

/// `Reducer::word_reduce`.
fn word_reduce(asm: &mut Asm, w: Ints, reducer: &Reducer) {
    // `(v, u) = self._2xq.lo_hi()`;
    // `self._2xq = u.widen_mul(self.r) + U::widen_hi(v >> 1)`
    let (v, u) = w.lo_hi(asm, reducer.q2x);
    let product = w.widen_mul(asm, u, reducer.r);
    asm.push([
        Instr::LocalGet(v),
        w.int(1),
        w.num(Num::I32ShrU, Num::I64ShrU),
    ]);
    let half = w.pop(asm);
    let high = w.widen_hi(asm, half);
    let sum = w.add(asm, product, high);
    assign(asm, reducer.q2x, sum);
}
