//! Conversions between 128-bit integers and floats: `compiler-builtins`'
//! `float/conv.rs`. `__floatuntisf`, `__floatuntidf`, `__floattisf` and
//! `__floattidf` are `int_to_float::u128_to_f32_bits` and
//! `u128_to_f64_bits` (the signed ones through `int_to_float::signed`);
//! `__fixunssfti`, `__fixunsdfti`, `__fixsfti` and `__fixdfti` are
//! `float_to_int_inner` for `u128` and `i128`.

use bluing_ty::ty::FloatTy;

use super::asm::{Asm, Pair};
use crate::abi::ValType;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// A float type's constants, as `Float` has them.
struct FloatParams {
    ty: FloatTy,
    /// `F::BITS`, `F::SIG_BITS`, `F::EXP_BITS`, `F::EXP_BIAS`.
    bits: u32,
    sig_bits: u32,
    exp_bits: u32,
    exp_bias: u32,
}

impl FloatParams {
    fn of(ty: FloatTy) -> FloatParams {
        match ty {
            FloatTy::F32 => FloatParams {
                ty,
                bits: 32,
                sig_bits: 23,
                exp_bits: 8,
                exp_bias: 127,
            },
            FloatTy::F64 => FloatParams {
                ty,
                bits: 64,
                sig_bits: 52,
                exp_bits: 11,
                exp_bias: 1023,
            },
        }
    }

    fn wide(&self) -> bool {
        self.ty == FloatTy::F64
    }

    /// The `F::Int` form of an operation.
    fn num(&self, narrow: Num, wide: Num) -> Instr {
        Instr::Num(if self.wide() { wide } else { narrow })
    }

    /// An `F::Int` constant.
    fn int(&self, value: u64) -> Instr {
        if self.wide() {
            Instr::I64Const(value as i64)
        } else {
            Instr::I32Const(value as u32 as i32)
        }
    }

    fn int_ty(&self) -> ValType {
        if self.wide() {
            ValType::I64
        } else {
            ValType::I32
        }
    }

    /// `F::EXP_MASK`
    fn exp_mask(&self) -> u64 {
        ((1 << self.exp_bits) - 1) << self.sig_bits
    }
}

/// `__floatunti*f` (`signed` false) or `__floatti*f` of the parameter.
pub(super) fn int_to_float(asm: &mut Asm, ty: FloatTy, signed: bool) {
    let f = FloatParams::of(ty);
    let i = Asm::param_pair(0);
    if !signed {
        u128_to_float_bits(asm, &f, i);
    } else {
        // `signed`: the sign bit `F::Int::cast_from_lossy(i >> (I::BITS -
        // 1)) << (F::BITS - 1)`, or'd into the conversion of
        // `i.unsigned_abs()`.
        let abs = asm.pair();
        asm.is_negative(i);
        asm.push([Instr::If(BlockType::Empty)]);
        asm.neg(abs, i);
        asm.push([Instr::Else]);
        asm.get(i);
        asm.set(abs);
        asm.push([Instr::End]);
        u128_to_float_bits(asm, &f, abs);
        asm.push([
            Instr::LocalGet(i.hi),
            Instr::I64Const(63),
            Instr::Num(Num::I64ShrS),
        ]);
        if !f.wide() {
            asm.push([Instr::Num(Num::I32WrapI64)]);
        }
        asm.push([
            f.int(u64::from(f.bits - 1)),
            f.num(Num::I32Shl, Num::I64Shl),
            f.num(Num::I32Or, Num::I64Or),
        ]);
    }
    asm.push([f.num(Num::F32ReinterpretI32, Num::F64ReinterpretI64)]);
}

/// Pushes `u128_to_f32_bits(i)` or `u128_to_f64_bits(i)`.
fn u128_to_float_bits(asm: &mut Asm, f: &FloatParams, i: Pair) {
    // `n = i.leading_zeros()`; `i_m = i.wrapping_shl(n)`
    asm.leading_zeros(i);
    let n = asm.pop_i32();
    asm.push([
        Instr::LocalGet(n),
        Instr::I32Const(127),
        Instr::Num(Num::I32And),
    ]);
    let amount = asm.pop_i32();
    let i_m = asm.pair();
    asm.shl(i_m, i, amount);
    // `m_base = (i_m >> shift_f_lt_i::<u128, F>()) as F::Int`, the shift
    // being `(128 - F::BITS) + F::EXP_BITS`.
    let shift = (128 - f.bits) + f.exp_bits;
    asm.push([
        Instr::LocalGet(i_m.hi),
        Instr::I64Const(i64::from(shift - 64)),
        Instr::Num(Num::I64ShrU),
    ]);
    if !f.wide() {
        asm.push([Instr::Num(Num::I32WrapI64)]);
    }
    let m_base = asm.local(f.int_ty());
    asm.push([Instr::LocalSet(m_base)]);
    // The dropped bits.
    if f.wide() {
        // `adj = ((i_m >> f64::EXP_BITS) | i_m & 0xFFFF_FFFF) as u64`
        asm.push([
            Instr::LocalGet(i_m.lo),
            Instr::I64Const(i64::from(f.exp_bits)),
            Instr::Num(Num::I64ShrU),
            Instr::LocalGet(i_m.hi),
            Instr::I64Const(i64::from(64 - f.exp_bits)),
            Instr::Num(Num::I64Shl),
            Instr::Num(Num::I64Or),
            Instr::LocalGet(i_m.lo),
            Instr::I64Const(0xFFFF_FFFF),
            Instr::Num(Num::I64And),
            Instr::Num(Num::I64Or),
        ]);
    } else {
        // `d1 = (i_m >> (128 - 32 - 23 - 1)) as u32`;
        // `d2 = (i_m << 32 >> 32 != 0) as u32`; `adj = d1 | d2`
        asm.push([
            Instr::LocalGet(i_m.hi),
            Instr::I64Const(i64::from(128 - f.bits - f.sig_bits - 1 - 64)),
            Instr::Num(Num::I64ShrU),
            Instr::Num(Num::I32WrapI64),
            Instr::LocalGet(i_m.hi),
            Instr::I64Const(0xFFFF_FFFF),
            Instr::Num(Num::I64And),
            Instr::LocalGet(i_m.lo),
            Instr::Num(Num::I64Or),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
            Instr::Num(Num::I32Or),
        ]);
    }
    let adj = asm.local(f.int_ty());
    asm.push([Instr::LocalSet(adj)]);
    // `m_adj`: `m_base + ((adj - ((adj >> (F::BITS - 1)) & !m_base)) >>
    // (F::BITS - 1))`
    let top = u64::from(f.bits - 1);
    asm.push([
        Instr::LocalGet(m_base),
        Instr::LocalGet(adj),
        Instr::LocalGet(adj),
        f.int(top),
        f.num(Num::I32ShrU, Num::I64ShrU),
        Instr::LocalGet(m_base),
        f.int(u64::MAX),
        f.num(Num::I32Xor, Num::I64Xor),
        f.num(Num::I32And, Num::I64And),
        f.num(Num::I32Sub, Num::I64Sub),
        f.int(top),
        f.num(Num::I32ShrU, Num::I64ShrU),
        f.num(Num::I32Add, Num::I64Add),
    ]);
    let m = asm.local(f.int_ty());
    asm.push([Instr::LocalSet(m)]);
    // `e = if i == 0 { 0 } else { exp::<u128, F>(n) - 1 }`, `exp` being
    // `F::EXP_BIAS - 1 + 128 - n`.
    asm.push([
        f.int(0),
        f.int(u64::from(f.exp_bias - 1 + 128 - 1)),
        Instr::LocalGet(n),
    ]);
    if f.wide() {
        asm.push([Instr::Num(Num::I64ExtendI32U)]);
    }
    asm.push([f.num(Num::I32Sub, Num::I64Sub)]);
    asm.is_zero(i);
    asm.push([Instr::Select]);
    // `repr`: `(e << F::SIG_BITS) + m`
    asm.push([
        f.int(u64::from(f.sig_bits)),
        f.num(Num::I32Shl, Num::I64Shl),
        Instr::LocalGet(m),
        f.num(Num::I32Add, Num::I64Add),
    ]);
}

/// `__fixuns*fti` (`signed` false) or `__fix*fti` of the parameter:
/// `float_to_int_inner` for `u128` or `i128`.
pub(super) fn float_to_int(asm: &mut Asm, ty: FloatTy, signed: bool) {
    let f = FloatParams::of(ty);
    // `I::MAX.ilog2()`
    let max_log = if signed { 126 } else { 127 };
    let int_max_exp = u64::from(f.exp_bias + max_log + 1);
    let foobar = u64::from(f.exp_bias + 128 - 1);
    // `fbits`: the bits, without the sign if `signed`.
    asm.push([
        Instr::LocalGet(0),
        f.num(Num::I32ReinterpretF32, Num::I64ReinterpretF64),
    ]);
    let bits = asm.local(f.int_ty());
    asm.push([Instr::LocalTee(bits)]);
    if signed {
        asm.push([f.int(!(1 << (f.bits - 1))), f.num(Num::I32And, Num::I64And)]);
    }
    let fbits = asm.local(f.int_ty());
    asm.push([Instr::LocalSet(fbits)]);
    // `f.is_sign_negative()`
    let negative = |asm: &mut Asm| {
        asm.push([
            Instr::LocalGet(bits),
            f.int(0),
            f.num(Num::I32LtS, Num::I64LtS),
        ]);
    };
    let zero = |asm: &mut Asm| {
        asm.push([Instr::I64Const(0), Instr::I64Const(0), Instr::Return]);
    };

    // `if fbits < F::ONE.to_bits()`: less than one rounds to 0.
    let one = u64::from(f.exp_bias) << f.sig_bits;
    asm.push([
        Instr::LocalGet(fbits),
        f.int(one),
        f.num(Num::I32LtU, Num::I64LtU),
    ]);
    asm.if_then(zero);

    // `else if fbits < F::Int::cast_from(int_max_exp) << F::SIG_BITS`
    asm.push([
        Instr::LocalGet(fbits),
        f.int(int_max_exp << f.sig_bits),
        f.num(Num::I32LtU, Num::I64LtU),
    ]);
    asm.if_then(|asm| {
        // `m_base = I::Unsigned::cast_from(fbits) << (128 - F::SIG_BITS -
        // 1)`, and the implicit bit: `m = (1 << 127) | m_base`.
        asm.push([Instr::LocalGet(fbits)]);
        if !f.wide() {
            asm.push([Instr::Num(Num::I64ExtendI32U)]);
        }
        asm.push([
            Instr::I64Const(i64::from(128 - f.sig_bits - 1 - 64)),
            Instr::Num(Num::I64Shl),
            Instr::I64Const(i64::MIN),
            Instr::Num(Num::I64Or),
        ]);
        let hi = asm.pop_i64();
        let m = Pair { lo: asm.zero(), hi };
        // `s = foobar - u32::cast_from(fbits >> F::SIG_BITS)`
        asm.push([
            Instr::I32Const(foobar as i32),
            Instr::LocalGet(fbits),
            f.int(u64::from(f.sig_bits)),
            f.num(Num::I32ShrU, Num::I64ShrU),
        ]);
        if f.wide() {
            asm.push([Instr::Num(Num::I32WrapI64)]);
        }
        asm.push([Instr::Num(Num::I32Sub)]);
        let s = asm.pop_i32();
        let unsigned = asm.pair();
        asm.lshr(unsigned, m, s);
        // `map_inbounds`: the sign back, if `signed`.
        if signed {
            negative(asm);
            asm.if_then(|asm| asm.neg(unsigned, unsigned));
        }
        asm.ret(&[unsigned]);
    });

    // `else if fbits <= F::EXP_MASK`: at least the maximum, infinity
    // included, is `out_of_bounds()`.
    asm.push([
        Instr::LocalGet(fbits),
        f.int(f.exp_mask()),
        f.num(Num::I32LeU, Num::I64LeU),
    ]);
    asm.if_then(|asm| {
        if signed {
            // `if f.is_sign_negative() { I::MIN } else { I::MAX }`
            asm.push([Instr::I64Const(0), Instr::I64Const(-1)]);
            negative(asm);
            asm.push([
                Instr::Select,
                Instr::I64Const(i64::MIN),
                Instr::I64Const(i64::MAX),
            ]);
            negative(asm);
            asm.push([Instr::Select, Instr::Return]);
        } else {
            asm.push([Instr::I64Const(-1), Instr::I64Const(-1), Instr::Return]);
        }
    });
    // NaN.
    asm.push([Instr::I64Const(0), Instr::I64Const(0)]);
}
