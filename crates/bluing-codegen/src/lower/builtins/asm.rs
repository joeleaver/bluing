//! [`Asm`]: a builtin's code as it is written, with the 128-bit arithmetic
//! the ports are written in. A 128-bit value is a [`Pair`] of `i64`
//! locals; an operation writes its result to a pair, which may be one of
//! its operands. Where the source's compiled code calls a builtin (a
//! 128-bit shift by a variable amount, a 128-bit product), so does the
//! port.

use super::Builtin;
use crate::abi::{ValType, WasmSig};
use crate::lower::Functions;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// A 128-bit value in two `i64` locals.
#[derive(Clone, Copy, Debug)]
pub(super) struct Pair {
    pub lo: u32,
    pub hi: u32,
}

pub(super) struct Asm<'f> {
    functions: &'f mut Functions,
    params: u32,
    pub locals: Vec<ValType>,
    pub code: Vec<Instr>,
    /// An `i64` local never written: zero.
    zero: Option<u32>,
}

impl<'f> Asm<'f> {
    pub fn new(functions: &'f mut Functions, sig: &WasmSig) -> Asm<'f> {
        Asm {
            functions,
            params: sig.params.len() as u32,
            locals: Vec::new(),
            code: Vec::new(),
            zero: None,
        }
    }

    pub fn push(&mut self, code: impl IntoIterator<Item = Instr>) {
        self.code.extend(code);
    }

    /// A new local of type `ty`.
    pub fn local(&mut self, ty: ValType) -> u32 {
        self.locals.push(ty);
        self.params + self.locals.len() as u32 - 1
    }

    /// The parameters `first` and `first + 1`, a 128-bit value.
    pub fn param_pair(first: u32) -> Pair {
        Pair {
            lo: first,
            hi: first + 1,
        }
    }

    /// New locals for a 128-bit value.
    pub fn pair(&mut self) -> Pair {
        Pair {
            lo: self.local(ValType::I64),
            hi: self.local(ValType::I64),
        }
    }

    /// An `i64` local holding zero.
    pub fn zero(&mut self) -> u32 {
        match self.zero {
            Some(zero) => zero,
            None => {
                let zero = self.local(ValType::I64);
                self.zero = Some(zero);
                zero
            }
        }
    }

    /// The `u64` in local `x`, widened to 128 bits.
    pub fn widen(&mut self, x: u32) -> Pair {
        Pair {
            lo: x,
            hi: self.zero(),
        }
    }

    /// Asserts `dst` may be written: not the zero local (a widened
    /// value's high half).
    fn check_written(&self, dst: Pair) {
        assert!(
            self.zero
                .is_none_or(|zero| dst.lo != zero && dst.hi != zero),
            "the zero local is never written"
        );
    }

    /// Pushes a 128-bit value: its low half, then its high half.
    pub fn get(&mut self, value: Pair) {
        self.push([Instr::LocalGet(value.lo), Instr::LocalGet(value.hi)]);
    }

    /// Pops a 128-bit value into `dst`.
    pub fn set(&mut self, dst: Pair) {
        self.check_written(dst);
        self.push([Instr::LocalSet(dst.hi), Instr::LocalSet(dst.lo)]);
    }

    /// Pops an `i64` into a new local.
    pub fn pop_i64(&mut self) -> u32 {
        let local = self.local(ValType::I64);
        self.push([Instr::LocalSet(local)]);
        local
    }

    /// Pops an `i32` into a new local.
    pub fn pop_i32(&mut self) -> u32 {
        let local = self.local(ValType::I32);
        self.push([Instr::LocalSet(local)]);
        local
    }

    /// Calls `builtin`, with its arguments pushed.
    pub fn call(&mut self, builtin: Builtin) {
        let index = self.functions.builtin(builtin);
        self.push([Instr::Call(index)]);
    }

    /// `dst = a + b`, wrapping.
    pub fn add(&mut self, dst: Pair, a: Pair, b: Pair) {
        self.check_written(dst);
        let lo = self.local(ValType::I64);
        self.push([
            Instr::LocalGet(a.lo),
            Instr::LocalGet(b.lo),
            Instr::Num(Num::I64Add),
            Instr::LocalSet(lo),
            Instr::LocalGet(a.hi),
            Instr::LocalGet(b.hi),
            Instr::Num(Num::I64Add),
            // The carry.
            Instr::LocalGet(lo),
            Instr::LocalGet(a.lo),
            Instr::Num(Num::I64LtU),
            Instr::Num(Num::I64ExtendI32U),
            Instr::Num(Num::I64Add),
            Instr::LocalSet(dst.hi),
            Instr::LocalGet(lo),
            Instr::LocalSet(dst.lo),
        ]);
    }

    /// `dst = a - b`, wrapping.
    pub fn sub(&mut self, dst: Pair, a: Pair, b: Pair) {
        self.check_written(dst);
        let lo = self.local(ValType::I64);
        self.push([
            Instr::LocalGet(a.lo),
            Instr::LocalGet(b.lo),
            Instr::Num(Num::I64Sub),
            Instr::LocalSet(lo),
            Instr::LocalGet(a.hi),
            Instr::LocalGet(b.hi),
            Instr::Num(Num::I64Sub),
            // The borrow.
            Instr::LocalGet(a.lo),
            Instr::LocalGet(b.lo),
            Instr::Num(Num::I64LtU),
            Instr::Num(Num::I64ExtendI32U),
            Instr::Num(Num::I64Sub),
            Instr::LocalSet(dst.hi),
            Instr::LocalGet(lo),
            Instr::LocalSet(dst.lo),
        ]);
    }

    /// `dst = 0 - a`, wrapping.
    pub fn neg(&mut self, dst: Pair, a: Pair) {
        let zero = self.zero();
        self.sub(dst, Pair { lo: zero, hi: zero }, a);
    }

    /// Pushes `a < b`, unsigned.
    pub fn lt_u(&mut self, a: Pair, b: Pair) {
        self.push([
            Instr::LocalGet(a.lo),
            Instr::LocalGet(b.lo),
            Instr::Num(Num::I64LtU),
            Instr::LocalGet(a.hi),
            Instr::LocalGet(b.hi),
            Instr::Num(Num::I64LtU),
            Instr::LocalGet(a.hi),
            Instr::LocalGet(b.hi),
            Instr::Num(Num::I64Eq),
            Instr::Select,
        ]);
    }

    /// Pushes `a == 0`.
    pub fn is_zero(&mut self, a: Pair) {
        self.push([
            Instr::LocalGet(a.lo),
            Instr::LocalGet(a.hi),
            Instr::Num(Num::I64Or),
            Instr::Num(Num::I64Eqz),
        ]);
    }

    /// Pushes `a < 0`, signed.
    pub fn is_negative(&mut self, a: Pair) {
        self.push([
            Instr::LocalGet(a.hi),
            Instr::I64Const(0),
            Instr::Num(Num::I64LtS),
        ]);
    }

    /// Pushes `a.leading_zeros()`, an `i32`.
    pub fn leading_zeros(&mut self, a: Pair) {
        self.push([
            Instr::LocalGet(a.lo),
            Instr::Num(Num::I64Clz),
            Instr::I64Const(64),
            Instr::Num(Num::I64Add),
            Instr::LocalGet(a.hi),
            Instr::Num(Num::I64Clz),
            Instr::LocalGet(a.hi),
            Instr::Num(Num::I64Eqz),
            Instr::Select,
            Instr::Num(Num::I32WrapI64),
        ]);
    }

    /// `dst = a >> amount`, logical, `amount` an `i32` local below 128
    /// (`__lshrti3`).
    pub fn lshr(&mut self, dst: Pair, a: Pair, amount: u32) {
        self.get(a);
        self.push([Instr::LocalGet(amount)]);
        self.call(Builtin::Lshrti3);
        self.set(dst);
    }

    /// `dst = a << amount`, `amount` an `i32` local below 128
    /// (`__ashlti3`).
    pub fn shl(&mut self, dst: Pair, a: Pair, amount: u32) {
        self.get(a);
        self.push([Instr::LocalGet(amount)]);
        self.call(Builtin::Ashlti3);
        self.set(dst);
    }

    /// `dst = a * b`, wrapping (`__multi3`).
    pub fn mul(&mut self, dst: Pair, a: Pair, b: Pair) {
        self.get(a);
        self.get(b);
        self.call(Builtin::Multi3);
        self.set(dst);
    }

    /// `if <condition on the stack> { <then> }`, `then` written by `f`.
    pub fn if_then(&mut self, f: impl FnOnce(&mut Self)) {
        self.push([Instr::If(BlockType::Empty)]);
        f(self);
        self.push([Instr::End]);
    }

    /// Returns the 128-bit values `values`.
    pub fn ret(&mut self, values: &[Pair]) {
        for &value in values {
            self.get(value);
        }
        self.push([Instr::Return]);
    }
}
