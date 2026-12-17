//! `__ashlti3`, `__ashrti3` and `__lshrti3`: `compiler-builtins`'
//! `int/shift.rs` (`Ashl::ashl`, `Ashr::ashr`, `Lshr::lshr` for 128 bits),
//! on the halves `lo` and `hi` of `a` and an amount `b` below 128. Each
//! case returns as the source's `if` does.

use super::asm::Asm;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// The parameters: `a`'s halves, then the amount.
const LO: u32 = 0;
const HI: u32 = 1;
const B: u32 = 2;

/// `n_h`, the bits of a half.
const N_H: i32 = 64;

/// The amount as an `i64`, to shift a half by.
fn amount() -> [Instr; 2] {
    [Instr::LocalGet(B), Instr::Num(Num::I64ExtendI32U)]
}

/// The amount less `n_h` (`shl - n_h`), as an `i64`.
fn amount_past_half() -> [Instr; 4] {
    [
        Instr::LocalGet(B),
        Instr::I32Const(N_H),
        Instr::Num(Num::I32Sub),
        Instr::Num(Num::I64ExtendI32U),
    ]
}

/// `n_h.wrapping_sub(shl)`, as an `i64`.
fn half_less_amount() -> [Instr; 4] {
    [
        Instr::I32Const(N_H),
        Instr::LocalGet(B),
        Instr::Num(Num::I32Sub),
        Instr::Num(Num::I64ExtendI32U),
    ]
}

/// `if shl & n_h != 0 { <code> }`, returning what `code` leaves.
fn if_past_half(asm: &mut Asm, code: impl IntoIterator<Item = Instr>) {
    asm.push([
        Instr::LocalGet(B),
        Instr::I32Const(N_H),
        Instr::Num(Num::I32And),
        Instr::If(BlockType::Empty),
    ]);
    asm.push(code);
    asm.push([Instr::Return, Instr::End]);
}

/// `else if shl == 0 { self }`.
fn if_zero(asm: &mut Asm) {
    asm.push([
        Instr::LocalGet(B),
        Instr::Num(Num::I32Eqz),
        Instr::If(BlockType::Empty),
        Instr::LocalGet(LO),
        Instr::LocalGet(HI),
        Instr::Return,
        Instr::End,
    ]);
}

/// `lo.logical_shr(shr) | hi.wrapping_shl(n_h.wrapping_sub(shr))`, the low
/// half of a right shift by less than `n_h`.
fn low_half_shifted_right(asm: &mut Asm) {
    asm.push([Instr::LocalGet(LO)]);
    asm.push(amount());
    asm.push([Instr::Num(Num::I64ShrU), Instr::LocalGet(HI)]);
    asm.push(half_less_amount());
    asm.push([Instr::Num(Num::I64Shl), Instr::Num(Num::I64Or)]);
}

pub(super) fn ashl(asm: &mut Asm) {
    // `self.lo().wrapping_shl(shl - n_h).widen_hi()`
    let mut past_half = vec![Instr::I64Const(0), Instr::LocalGet(LO)];
    past_half.extend(amount_past_half());
    past_half.push(Instr::Num(Num::I64Shl));
    if_past_half(asm, past_half);
    if_zero(asm);
    // `from_lo_hi(lo.wrapping_shl(shl),
    //     lo.logical_shr(n_h.wrapping_sub(shl)) | hi.wrapping_shl(shl))`
    asm.push([Instr::LocalGet(LO)]);
    asm.push(amount());
    asm.push([Instr::Num(Num::I64Shl), Instr::LocalGet(LO)]);
    asm.push(half_less_amount());
    asm.push([Instr::Num(Num::I64ShrU), Instr::LocalGet(HI)]);
    asm.push(amount());
    asm.push([Instr::Num(Num::I64Shl), Instr::Num(Num::I64Or)]);
}

pub(super) fn ashr(asm: &mut Asm) {
    // `from_lo_hi(hi.wrapping_shr(shr - n_h), hi.wrapping_shr(n_h - 1))`
    let mut past_half = vec![Instr::LocalGet(HI)];
    past_half.extend(amount_past_half());
    past_half.extend([
        Instr::Num(Num::I64ShrS),
        Instr::LocalGet(HI),
        Instr::I64Const(i64::from(N_H - 1)),
        Instr::Num(Num::I64ShrS),
    ]);
    if_past_half(asm, past_half);
    if_zero(asm);
    // `from_lo_hi(lo.logical_shr(shr) | hi.wrapping_shl(n_h - shr),
    //     hi.wrapping_shr(shr))`
    low_half_shifted_right(asm);
    asm.push([Instr::LocalGet(HI)]);
    asm.push(amount());
    asm.push([Instr::Num(Num::I64ShrS)]);
}

pub(super) fn lshr(asm: &mut Asm) {
    // `hi.logical_shr(shr - n_h).zero_widen()`
    let mut past_half = vec![Instr::LocalGet(HI)];
    past_half.extend(amount_past_half());
    past_half.extend([Instr::Num(Num::I64ShrU), Instr::I64Const(0)]);
    if_past_half(asm, past_half);
    if_zero(asm);
    // `from_lo_hi(lo.logical_shr(shr) | hi.wrapping_shl(n_h - shr),
    //     hi.logical_shr(shr))`
    low_half_shifted_right(asm);
    asm.push([Instr::LocalGet(HI)]);
    asm.push(amount());
    asm.push([Instr::Num(Num::I64ShrU)]);
}
