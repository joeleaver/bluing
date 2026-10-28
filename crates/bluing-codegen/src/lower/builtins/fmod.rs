//! `fmodf` and `fmod`: `libm`'s `math/generic/fmod.rs` (`fmod`,
//! `into_sig_exp` and `reduction`) for `f32` and `f64`. `reduction` is a
//! builtin of its own, as it is a function of its own there; it calls
//! `linear_mul_reduction` (`modular.rs`).

use bluing_ty::ty::FloatTy;

use super::Builtin;
use super::asm::Asm;
use super::ints::Ints;
use crate::abi::ValType;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// `fmod(x, y)`.
pub(super) fn fmod(asm: &mut Asm, ty: FloatTy) {
    let w = Ints::of(ty);
    let (x, y) = (0, 1);
    let sign = 1u64 << (w.bits() - 1);
    let exp = w.exp_mask();
    let to_bits = w.num(Num::I32ReinterpretF32, Num::I64ReinterpretF64);
    // `sx = x.to_bits() & F::SIGN_MASK`, `ux`, `uy` without it.
    asm.push([
        Instr::LocalGet(x),
        to_bits.clone(),
        w.int(sign),
        w.num(Num::I32And, Num::I64And),
    ]);
    let sx = w.pop(asm);
    for value in [x, y] {
        asm.push([
            Instr::LocalGet(value),
            to_bits.clone(),
            w.int(!sign),
            w.num(Num::I32And, Num::I64And),
        ]);
    }
    let uy = w.pop(asm);
    let ux = w.pop(asm);

    // `x_nan_or_inf = ux & F::EXP_MASK == F::EXP_MASK`;
    // `y_nan_or_zero = uy.wrapping_sub(1) & F::EXP_MASK == F::EXP_MASK`
    asm.push([
        Instr::LocalGet(ux),
        w.int(exp),
        w.num(Num::I32And, Num::I64And),
        w.int(exp),
        w.num(Num::I32Eq, Num::I64Eq),
        Instr::LocalGet(uy),
        w.int(1),
        w.num(Num::I32Sub, Num::I64Sub),
        w.int(exp),
        w.num(Num::I32And, Num::I64And),
        w.int(exp),
        w.num(Num::I32Eq, Num::I64Eq),
        Instr::Num(Num::I32Or),
    ]);
    asm.if_then(|asm| {
        // `(x * y) / (x * y)`
        let mul = w.num(Num::F32Mul, Num::F64Mul);
        asm.push([
            Instr::LocalGet(x),
            Instr::LocalGet(y),
            mul.clone(),
            Instr::LocalGet(x),
            Instr::LocalGet(y),
            mul,
            w.num(Num::F32Div, Num::F64Div),
            Instr::Return,
        ]);
    });

    // `if ux < uy { return x; }`: |x| < |y|.
    asm.push([
        Instr::LocalGet(ux),
        Instr::LocalGet(uy),
        w.num(Num::I32LtU, Num::I64LtU),
    ]);
    asm.if_then(|asm| asm.push([Instr::LocalGet(x), Instr::Return]));

    let (num, ex) = into_sig_exp(asm, w, ux);
    let (div, ey) = into_sig_exp(asm, w, uy);
    // `rem = reduction::<F>(num, ex - ey, div)`
    asm.push([
        Instr::LocalGet(num),
        Instr::LocalGet(ex),
        Instr::LocalGet(ey),
        Instr::Num(Num::I32Sub),
        Instr::LocalGet(div),
    ]);
    asm.call(Builtin::Reduction(ty));
    let rem = w.pop(asm);

    // `if rem.is_zero() { return F::from_bits(sx); }`
    let from_bits = w.num(Num::F32ReinterpretI32, Num::F64ReinterpretI64);
    asm.push([Instr::LocalGet(rem), w.num(Num::I32Eqz, Num::I64Eqz)]);
    asm.if_then(|asm| asm.push([Instr::LocalGet(sx), from_bits.clone(), Instr::Return]));

    // `shift = ey.min(F::SIG_BITS - rem.ilog2())`, `ilog2` being `BITS - 1
    // - leading_zeros`.
    asm.push([
        Instr::I32Const(w.sig_bits() as i32),
        Instr::I32Const(w.bits() as i32 - 1),
        Instr::LocalGet(rem),
        w.num(Num::I32Clz, Num::I64Clz),
    ]);
    if w.wide {
        asm.push([Instr::Num(Num::I32WrapI64)]);
    }
    asm.push([Instr::Num(Num::I32Sub), Instr::Num(Num::I32Sub)]);
    let limit = asm.pop_i32();
    asm.push([
        Instr::LocalGet(ey),
        Instr::LocalGet(limit),
        Instr::LocalGet(ey),
        Instr::LocalGet(limit),
        Instr::Num(Num::I32LtU),
        Instr::Select,
    ]);
    let shift = asm.pop_i32();
    // `bits = (rem << shift) + (F::Int::cast_from(ey - shift) <<
    // F::SIG_BITS)`; `F::from_bits(sx + bits)`
    asm.push([Instr::LocalGet(sx), Instr::LocalGet(rem)]);
    w.amount(asm, shift);
    asm.push([
        w.num(Num::I32Shl, Num::I64Shl),
        Instr::LocalGet(ey),
        Instr::LocalGet(shift),
        Instr::Num(Num::I32Sub),
    ]);
    if w.wide {
        asm.push([Instr::Num(Num::I64ExtendI32U)]);
    }
    asm.push([
        w.int(u64::from(w.sig_bits())),
        w.num(Num::I32Shl, Num::I64Shl),
        w.num(Num::I32Add, Num::I64Add),
        w.num(Num::I32Add, Num::I64Add),
        from_bits,
    ]);
}

/// `into_sig_exp::<F>(bits)`: the significand with the implicit bit (0 if
/// subnormal), in a new `U` local, and the exponent past 1, in a new
/// `i32` local.
fn into_sig_exp(asm: &mut Asm, w: Ints, bits: u32) -> (u32, u32) {
    let implicit = 1u64 << w.sig_bits();
    // `bits &= !F::SIGN_MASK`
    asm.push([
        Instr::LocalGet(bits),
        w.int(!(1u64 << (w.bits() - 1))),
        w.num(Num::I32And, Num::I64And),
    ]);
    let bits = w.pop(asm);
    // `sat = bits.checked_sub(F::IMPLICIT_BIT).unwrap_or(F::Int::ZERO)`
    asm.push([
        Instr::LocalGet(bits),
        w.int(implicit),
        w.num(Num::I32Sub, Num::I64Sub),
        w.int(0),
        Instr::LocalGet(bits),
        w.int(implicit),
        w.num(Num::I32GeU, Num::I64GeU),
        Instr::Select,
    ]);
    let sat = w.pop(asm);
    // `(bits - (sat & F::EXP_MASK), u32::cast_from(sat >> F::SIG_BITS))`
    asm.push([
        Instr::LocalGet(bits),
        Instr::LocalGet(sat),
        w.int(w.exp_mask()),
        w.num(Num::I32And, Num::I64And),
        w.num(Num::I32Sub, Num::I64Sub),
    ]);
    let sig = w.pop(asm);
    asm.push([
        Instr::LocalGet(sat),
        w.int(u64::from(w.sig_bits())),
        w.num(Num::I32ShrU, Num::I64ShrU),
    ]);
    if w.wide {
        asm.push([Instr::Num(Num::I32WrapI64)]);
    }
    let exp = asm.pop_i32();
    (sig, exp)
}

/// Pushes `x.checked_sub(y).unwrap_or(x)` of `U` locals.
pub(super) fn checked_sub_or_self(asm: &mut Asm, w: Ints, x: u32, y: u32) {
    asm.push([
        Instr::LocalGet(x),
        Instr::LocalGet(y),
        w.num(Num::I32Sub, Num::I64Sub),
        Instr::LocalGet(x),
        Instr::LocalGet(x),
        Instr::LocalGet(y),
        w.num(Num::I32GeU, Num::I64GeU),
        Instr::Select,
    ]);
}

/// `reduction::<F>(x, e, y)`: `(x * 2.pow(e)) % y` without overflow.
pub(super) fn reduction(asm: &mut Asm, ty: FloatTy) {
    let w = Ints::of(ty);
    let (x, e, y) = (0, 1, 2);
    // Ensure `x < 2y`: `if x >= (y << 1) { x %= y; }`
    asm.push([
        Instr::LocalGet(x),
        Instr::LocalGet(y),
        w.int(1),
        w.num(Num::I32Shl, Num::I64Shl),
        w.num(Num::I32GeU, Num::I64GeU),
    ]);
    asm.if_then(|asm| {
        asm.push([
            Instr::LocalGet(x),
            Instr::LocalGet(y),
            w.num(Num::I32RemU, Num::I64RemU),
            Instr::LocalSet(x),
        ]);
    });

    // `if F::BITS == 64 && e < 32`: the simple implementation.
    if w.wide {
        asm.push([
            Instr::LocalGet(e),
            Instr::I32Const(32),
            Instr::Num(Num::I32LtU),
        ]);
        asm.if_then(|asm| {
            // `for _ in 0..e { x = x.checked_sub(y).unwrap_or(x); x <<= 1; }`
            let i = asm.local(ValType::I32);
            asm.push([
                Instr::Block(BlockType::Empty),
                Instr::Loop(BlockType::Empty),
                Instr::LocalGet(i),
                Instr::LocalGet(e),
                Instr::Num(Num::I32GeU),
                Instr::BrIf(1),
            ]);
            checked_sub_or_self(asm, w, x, y);
            asm.push([
                w.int(1),
                w.num(Num::I32Shl, Num::I64Shl),
                Instr::LocalSet(x),
                Instr::LocalGet(i),
                Instr::I32Const(1),
                Instr::Num(Num::I32Add),
                Instr::LocalSet(i),
                Instr::Br(0),
                Instr::End,
                Instr::End,
            ]);
            checked_sub_or_self(asm, w, x, y);
            asm.push([Instr::Return]);
        });
    }

    // Fast path for short reductions: `if e < F::BITS`.
    asm.push([
        Instr::LocalGet(e),
        Instr::I32Const(w.bits() as i32),
        Instr::Num(Num::I32LtU),
    ]);
    asm.if_then(|asm| {
        // `w = x.widen() << e`; `if let Some((_, r)) =
        // w.checked_narrowing_div_rem(y) { return r; }`
        let widened = w.widen(asm, x);
        let shifted = w.shl(asm, widened, e);
        let (_, hi) = w.lo_hi(asm, shifted);
        asm.push([
            Instr::LocalGet(hi),
            Instr::LocalGet(y),
            w.num(Num::I32LtU, Num::I64LtU),
        ]);
        asm.if_then(|asm| {
            let (_, r) = w.narrowing_div_rem(asm, shifted, y);
            asm.push([Instr::LocalGet(r), Instr::Return]);
        });
    });

    // Assumes `x < 2y`.
    asm.push([Instr::LocalGet(x), Instr::LocalGet(e), Instr::LocalGet(y)]);
    asm.call(Builtin::LinearMulReduction(ty));
}
