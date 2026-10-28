//! Operators and casts on 128-bit integers, held as two `i64`s (the low
//! half first). What rustc's wasm32 code computes inline is inline here:
//! addition and subtraction with the carry, their checked forms, bitwise
//! operators, comparisons, `!`, negation and casts between integers.
//! Shifts, multiplication and division call the builtins rustc's code
//! calls (`builtins/`); unsigned checked multiplication is LLVM's
//! expansion, three products by `__multi3`.

use bluing_mir::mir::{BinOp, Operand, UnOp};

use super::Unsupported;
use super::builtins::Builtin;
use super::function::FunctionCx;
use super::rvalue::Int;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// A 128-bit value in two wasm locals.
#[derive(Clone, Copy)]
struct Halves {
    lo: u32,
    hi: u32,
}

impl FunctionCx<'_, '_, '_> {
    /// `operand`'s value, in new locals.
    fn wide_operand(&mut self, operand: &Operand) -> Result<Halves, Unsupported> {
        self.push_operand(operand)?;
        Ok(self.pop_halves())
    }

    /// Pops a 128-bit value into new locals.
    fn pop_halves(&mut self) -> Halves {
        let halves = Halves {
            lo: self.new_local(ValType::I64),
            hi: self.new_local(ValType::I64),
        };
        self.code.push(Instr::LocalSet(halves.hi));
        self.code.push(Instr::LocalSet(halves.lo));
        halves
    }

    pub(super) fn push_wide_binary(
        &mut self,
        op: BinOp,
        signed: bool,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        match op {
            BinOp::Shl | BinOp::Shr => return self.push_wide_shift(op, signed, lhs, rhs),
            BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let builtin = match (op, signed) {
                    (BinOp::Mul, _) => Builtin::Multi3,
                    (BinOp::Div, false) => Builtin::Udivti3,
                    (BinOp::Div, true) => Builtin::Divti3,
                    (_, false) => Builtin::Umodti3,
                    (_, true) => Builtin::Modti3,
                };
                return self.push_wide_call(builtin, lhs, rhs);
            }
            // Its overflow is the third result, as a `bool` is held.
            BinOp::MulWithOverflow if signed => {
                return self.push_wide_call(Builtin::Muloti4, lhs, rhs);
            }
            BinOp::MulWithOverflow => return self.push_unsigned_mul_with_overflow(lhs, rhs),
            _ => {}
        }
        let a = self.wide_operand(lhs)?;
        let b = self.wide_operand(rhs)?;
        let get = Instr::LocalGet;
        match op {
            BinOp::Add => self.push_add(a, b),
            BinOp::Sub => self.push_sub(a, b),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let num = match op {
                    BinOp::BitAnd => Num::I64And,
                    BinOp::BitOr => Num::I64Or,
                    _ => Num::I64Xor,
                };
                self.code.extend([get(a.lo), get(b.lo), Instr::Num(num)]);
                self.code.extend([get(a.hi), get(b.hi), Instr::Num(num)]);
            }
            BinOp::Eq => self.code.extend([
                get(a.lo),
                get(b.lo),
                Instr::Num(Num::I64Eq),
                get(a.hi),
                get(b.hi),
                Instr::Num(Num::I64Eq),
                Instr::Num(Num::I32And),
            ]),
            BinOp::Ne => self.code.extend([
                get(a.lo),
                get(b.lo),
                Instr::Num(Num::I64Ne),
                get(a.hi),
                get(b.hi),
                Instr::Num(Num::I64Ne),
                Instr::Num(Num::I32Or),
            ]),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.push_order(op, signed, a, b),
            BinOp::AddWithOverflow | BinOp::SubWithOverflow => {
                let add = op == BinOp::AddWithOverflow;
                if add {
                    self.push_add(a, b);
                } else {
                    self.push_sub(a, b);
                }
                let result = self.pop_halves();
                self.code.extend([get(result.lo), get(result.hi)]);
                match (add, signed) {
                    // A carry makes the sum smaller than an operand.
                    (true, false) => self.push_order(BinOp::Lt, false, result, a),
                    // A borrow: the subtrahend was bigger.
                    (false, false) => self.push_order(BinOp::Lt, false, a, b),
                    // The result's sign is not what the operands' say (as
                    // for 64 bits, on the high halves).
                    (true, true) => self.code.extend([
                        get(a.hi),
                        get(result.hi),
                        Instr::Num(Num::I64Xor),
                        get(b.hi),
                        get(result.hi),
                        Instr::Num(Num::I64Xor),
                        Instr::Num(Num::I64And),
                        Instr::I64Const(0),
                        Instr::Num(Num::I64LtS),
                    ]),
                    (false, true) => self.code.extend([
                        get(a.hi),
                        get(b.hi),
                        Instr::Num(Num::I64Xor),
                        get(a.hi),
                        get(result.hi),
                        Instr::Num(Num::I64Xor),
                        Instr::Num(Num::I64And),
                        Instr::I64Const(0),
                        Instr::Num(Num::I64LtS),
                    ]),
                }
            }
            BinOp::Shl
            | BinOp::Shr
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::MulWithOverflow => {
                unreachable!("handled above")
            }
        }
        Ok(())
    }

    /// Pushes what `builtin` gives for `lhs` and `rhs`.
    fn push_wide_call(
        &mut self,
        builtin: Builtin,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        self.push_operand(lhs)?;
        self.push_operand(rhs)?;
        let index = self.functions.builtin(builtin);
        self.code.push(Instr::Call(index));
        Ok(())
    }

    /// `(a * b, whether it overflowed)` for `u128`s, as LLVM expands it on
    /// wasm32: the products `a.lo * b.lo`, `a.hi * b.lo` and `a.lo * b.hi`
    /// (128 bits each, by `__multi3`); the result's high half is the
    /// first's plus the others' low halves. It overflowed if both high
    /// halves are not zero, if either other product has a high half, or if
    /// that sum carries.
    fn push_unsigned_mul_with_overflow(
        &mut self,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        let a = self.wide_operand(lhs)?;
        let b = self.wide_operand(rhs)?;
        let multi3 = self.functions.builtin(Builtin::Multi3);
        let get = Instr::LocalGet;
        let product = |fx: &mut Self, x: u32, y: u32| {
            fx.code.extend([
                get(x),
                Instr::I64Const(0),
                get(y),
                Instr::I64Const(0),
                Instr::Call(multi3),
            ]);
            fx.pop_halves()
        };
        let low = product(self, a.lo, b.lo);
        let cross_a = product(self, a.hi, b.lo);
        let cross_b = product(self, a.lo, b.hi);
        let sum = self.new_local(ValType::I64);
        let hi = self.new_local(ValType::I64);
        self.code.extend([
            get(cross_a.lo),
            get(cross_b.lo),
            Instr::Num(Num::I64Add),
            Instr::LocalTee(sum),
            get(low.hi),
            Instr::Num(Num::I64Add),
            Instr::LocalSet(hi),
            get(low.lo),
            get(hi),
            // Both high halves.
            get(a.hi),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
            get(b.hi),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
            Instr::Num(Num::I32And),
            // A cross product's high half.
            get(cross_a.hi),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
            Instr::Num(Num::I32Or),
            get(cross_b.hi),
            Instr::I64Const(0),
            Instr::Num(Num::I64Ne),
            Instr::Num(Num::I32Or),
            // The carry.
            get(hi),
            get(sum),
            Instr::Num(Num::I64LtU),
            Instr::Num(Num::I32Or),
        ]);
        Ok(())
    }

    /// Pushes `a + b`, wrapping: the low halves' sum, then the high halves'
    /// with its carry.
    fn push_add(&mut self, a: Halves, b: Halves) {
        let lo = self.new_local(ValType::I64);
        let get = Instr::LocalGet;
        self.code.extend([
            get(a.lo),
            get(b.lo),
            Instr::Num(Num::I64Add),
            Instr::LocalTee(lo),
            get(a.hi),
            get(b.hi),
            Instr::Num(Num::I64Add),
            get(lo),
            get(a.lo),
            Instr::Num(Num::I64LtU),
            Instr::Num(Num::I64ExtendI32U),
            Instr::Num(Num::I64Add),
        ]);
    }

    /// Pushes `a - b`, wrapping: the low halves' difference, then the high
    /// halves' less its borrow.
    fn push_sub(&mut self, a: Halves, b: Halves) {
        let get = Instr::LocalGet;
        self.code.extend([
            get(a.lo),
            get(b.lo),
            Instr::Num(Num::I64Sub),
            get(a.hi),
            get(b.hi),
            Instr::Num(Num::I64Sub),
            get(a.lo),
            get(b.lo),
            Instr::Num(Num::I64LtU),
            Instr::Num(Num::I64ExtendI32U),
            Instr::Num(Num::I64Sub),
        ]);
    }

    /// Pushes `a op b` for an ordering `op`: the low halves' unsigned order
    /// where the high halves are equal, else the high halves' strict order.
    fn push_order(&mut self, op: BinOp, signed: bool, a: Halves, b: Halves) {
        let (low, high) = match (op, signed) {
            (BinOp::Lt, true) => (Num::I64LtU, Num::I64LtS),
            (BinOp::Lt, false) => (Num::I64LtU, Num::I64LtU),
            (BinOp::Le, true) => (Num::I64LeU, Num::I64LtS),
            (BinOp::Le, false) => (Num::I64LeU, Num::I64LtU),
            (BinOp::Gt, true) => (Num::I64GtU, Num::I64GtS),
            (BinOp::Gt, false) => (Num::I64GtU, Num::I64GtU),
            (BinOp::Ge, true) => (Num::I64GeU, Num::I64GtS),
            (BinOp::Ge, false) => (Num::I64GeU, Num::I64GtU),
            _ => unreachable!("`{op:?}` is not an ordering"),
        };
        let get = Instr::LocalGet;
        self.code.extend([
            get(a.lo),
            get(b.lo),
            Instr::Num(low),
            get(a.hi),
            get(b.hi),
            Instr::Num(high),
            get(a.hi),
            get(b.hi),
            Instr::Num(Num::I64Eq),
            Instr::Select,
        ]);
    }

    /// A shift by its amount modulo 128 (of any integer type), by the
    /// builtin rustc's code calls.
    fn push_wide_shift(
        &mut self,
        op: BinOp,
        signed: bool,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        self.push_operand(lhs)?;
        self.push_shift_amount(rhs)?;
        self.code
            .extend([Instr::I32Const(127), Instr::Num(Num::I32And)]);
        let builtin = match (op, signed) {
            (BinOp::Shl, _) => Builtin::Ashlti3,
            (_, true) => Builtin::Ashrti3,
            (_, false) => Builtin::Lshrti3,
        };
        let index = self.functions.builtin(builtin);
        self.code.push(Instr::Call(index));
        Ok(())
    }

    /// Pushes the low 32 bits of a shift amount of any integer type: all
    /// that a shift of up to 128 bits reads.
    fn push_shift_amount(&mut self, amount: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(amount);
        let int = self.int_of(ty)?;
        self.push_operand(amount)?;
        if int.size == 16 {
            self.code.push(Instr::Drop);
        }
        if int.size >= 8 {
            self.code.push(Instr::Num(Num::I32WrapI64));
        }
        Ok(())
    }

    pub(super) fn push_wide_unary(
        &mut self,
        op: UnOp,
        operand: &Operand,
    ) -> Result<(), Unsupported> {
        let x = self.wide_operand(operand)?;
        let get = Instr::LocalGet;
        match op {
            UnOp::Not => self.code.extend([
                get(x.lo),
                Instr::I64Const(-1),
                Instr::Num(Num::I64Xor),
                get(x.hi),
                Instr::I64Const(-1),
                Instr::Num(Num::I64Xor),
            ]),
            UnOp::Neg => {
                let zero = self.new_local(ValType::I64);
                self.push_sub(Halves { lo: zero, hi: zero }, x);
            }
            UnOp::PtrMetadata => unreachable!("not an operator on integers"),
        }
        Ok(())
    }

    /// A cast between integers where either is 128 bits: truncating keeps
    /// the low half (and wraps and extends it as a narrower integer's);
    /// widening extends as the source's signedness says.
    pub(super) fn push_wide_cast(
        &mut self,
        source: Int,
        target: Int,
        operand: &Operand,
    ) -> Result<(), Unsupported> {
        self.push_operand(operand)?;
        match (source.size == 16, target.size == 16) {
            (true, true) => {}
            (true, false) => {
                self.code.push(Instr::Drop);
                if !target.wide() {
                    self.code.push(Instr::Num(Num::I32WrapI64));
                    if target.size < 4 {
                        self.extend_narrow(target);
                    }
                }
            }
            (false, true) => {
                if !source.wide() {
                    self.code.push(Instr::Num(if source.signed {
                        Num::I64ExtendI32S
                    } else {
                        Num::I64ExtendI32U
                    }));
                }
                if source.signed {
                    let lo = self.new_local(ValType::I64);
                    self.code.extend([
                        Instr::LocalTee(lo),
                        Instr::LocalGet(lo),
                        Instr::I64Const(63),
                        Instr::Num(Num::I64ShrS),
                    ]);
                } else {
                    self.code.push(Instr::I64Const(0));
                }
            }
            (false, false) => unreachable!("a cast with a 128-bit integer"),
        }
        Ok(())
    }
}
