//! Operators and casts on integers of up to 64 bits, `bool`s and `char`s
//! (those on floats are `float.rs`, on 128-bit integers `wide.rs`),
//! as MIR means them (rustc's interpreter computes the same): arithmetic
//! wraps, a `WithOverflow` form also gives whether it overflowed, a shift
//! takes its amount modulo the width. Division by zero and overflowing
//! division never reach the operator: MIR asserts first.
//!
//! An integer narrower than 32 bits is extended in its `i32` (see
//! `operand.rs`); an operation that can leave its width extends the
//! result again.

use bluing_mir::mir::{BinOp, CastKind, Operand, PointerCoercion, UnOp};
use bluing_ty::layout::Primitive;
use bluing_ty::ty::{Ty, TyKind};

use super::Unsupported;
use super::analyze::layout_of;
use super::function::{FunctionCx, scalars_of};
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// An integer type (`bool` and `char` among them) as wasm holds it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Int {
    /// In bytes: 1, 2, 4, 8 or 16 (`wide.rs`'s).
    pub size: u64,
    pub signed: bool,
}

impl Int {
    /// Whether it is held in an `i64`.
    pub fn wide(self) -> bool {
        self.size == 8
    }

    /// The `i32` form of an operation if the integer is held in one, else
    /// the `i64` form.
    fn num(self, narrow: Num, wide: Num) -> Instr {
        Instr::Num(if self.wide() { wide } else { narrow })
    }

    fn constant(self, value: i64) -> Instr {
        if self.wide() {
            Instr::I64Const(value)
        } else {
            Instr::I32Const(value as i32)
        }
    }
}

impl FunctionCx<'_, '_, '_> {
    /// The integer type `ty` is, or what about it is not lowered yet.
    pub(super) fn int_of(&mut self, ty: Ty) -> Result<Int, Unsupported> {
        let layout = layout_of(self.ev, ty, self.substs);
        let [scalar] = scalars_of(&layout)[..] else {
            unreachable!("an operator's operands are scalars")
        };
        match scalar.primitive() {
            Primitive::Int(integer, signed) => Ok(Int {
                size: integer.size(),
                signed,
            }),
            Primitive::Float(_) => unreachable!("floats are `float.rs`'s"),
            // A function pointer is a table slot (`fn_ptr.rs`); other
            // pointers are addresses in memory, from step 5.
            Primitive::Pointer if matches!(self.ev.cx.interner.kind(ty), TyKind::FnPtr(_)) => {
                Ok(Int {
                    size: 4,
                    signed: false,
                })
            }
            Primitive::Pointer => Err(Unsupported::new("pointer operators")),
        }
    }

    pub(super) fn operand_ty(&mut self, operand: &Operand) -> Ty {
        let ty = operand.ty(&self.body.local_decls, &mut self.ev.cx.interner);
        bluing_mir::mono::instance::monomorphize(self.ev, ty, self.substs)
    }

    /// Extends the value on the stack from its width, which an operation
    /// may have left.
    pub(super) fn extend_narrow(&mut self, int: Int) {
        match (int.size, int.signed) {
            (1, true) => self.code.push(Instr::Num(Num::I32Extend8S)),
            (2, true) => self.code.push(Instr::Num(Num::I32Extend16S)),
            (1 | 2, false) => {
                let mask = (1i64 << (int.size * 8)) - 1;
                self.code.push(Instr::I32Const(mask as i32));
                self.code.push(Instr::Num(Num::I32And));
            }
            _ => {}
        }
    }

    pub fn push_binary(
        &mut self,
        op: BinOp,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        let ty = self.operand_ty(lhs);
        if let Some(float) = self.float_of(ty) {
            return self.push_float_binary(op, float, lhs, rhs);
        }
        let int = self.int_of(ty)?;
        if int.size == 16 {
            return self.push_wide_binary(op, int.signed, lhs, rhs);
        }
        match op {
            BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow => {
                return self.push_with_overflow(op, int, lhs, rhs);
            }
            BinOp::Shl | BinOp::Shr => return self.push_shift(op, int, lhs, rhs),
            _ => {}
        }
        self.push_operand(lhs)?;
        self.push_operand(rhs)?;
        let s = int.signed;
        let instr = match op {
            BinOp::Add => int.num(Num::I32Add, Num::I64Add),
            BinOp::Sub => int.num(Num::I32Sub, Num::I64Sub),
            BinOp::Mul => int.num(Num::I32Mul, Num::I64Mul),
            BinOp::Div if s => int.num(Num::I32DivS, Num::I64DivS),
            BinOp::Div => int.num(Num::I32DivU, Num::I64DivU),
            BinOp::Rem if s => int.num(Num::I32RemS, Num::I64RemS),
            BinOp::Rem => int.num(Num::I32RemU, Num::I64RemU),
            BinOp::BitAnd => int.num(Num::I32And, Num::I64And),
            BinOp::BitOr => int.num(Num::I32Or, Num::I64Or),
            BinOp::BitXor => int.num(Num::I32Xor, Num::I64Xor),
            BinOp::Eq => int.num(Num::I32Eq, Num::I64Eq),
            BinOp::Ne => int.num(Num::I32Ne, Num::I64Ne),
            BinOp::Lt if s => int.num(Num::I32LtS, Num::I64LtS),
            BinOp::Lt => int.num(Num::I32LtU, Num::I64LtU),
            BinOp::Le if s => int.num(Num::I32LeS, Num::I64LeS),
            BinOp::Le => int.num(Num::I32LeU, Num::I64LeU),
            BinOp::Gt if s => int.num(Num::I32GtS, Num::I64GtS),
            BinOp::Gt => int.num(Num::I32GtU, Num::I64GtU),
            BinOp::Ge if s => int.num(Num::I32GeS, Num::I64GeS),
            BinOp::Ge => int.num(Num::I32GeU, Num::I64GeU),
            BinOp::AddWithOverflow
            | BinOp::SubWithOverflow
            | BinOp::MulWithOverflow
            | BinOp::Shl
            | BinOp::Shr => unreachable!("handled above"),
        };
        self.code.push(instr);
        // Wrapping can leave a narrow integer's width; division, the
        // bitwise operators and comparisons cannot.
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            self.extend_narrow(int);
        }
        Ok(())
    }

    /// A shift by its amount modulo the width (the amount may be of any
    /// integer type).
    fn push_shift(
        &mut self,
        op: BinOp,
        int: Int,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        self.push_operand(lhs)?;
        let amount_ty = self.operand_ty(rhs);
        let amount = self.int_of(amount_ty)?;
        self.push_operand(rhs)?;
        // The amount in the shifted value's type: its low bits are all
        // that matter (a 128-bit amount's low half).
        if amount.size == 16 {
            self.code.push(Instr::Drop);
        }
        match (amount.size >= 8, int.wide()) {
            (true, false) => self.code.push(Instr::Num(Num::I32WrapI64)),
            (false, true) => self.code.push(Instr::Num(Num::I64ExtendI32U)),
            _ => {}
        }
        self.code.push(int.constant(int.size as i64 * 8 - 1));
        self.code.push(int.num(Num::I32And, Num::I64And));
        let instr = match (op, int.signed) {
            (BinOp::Shl, _) => int.num(Num::I32Shl, Num::I64Shl),
            (_, true) => int.num(Num::I32ShrS, Num::I64ShrS),
            (_, false) => int.num(Num::I32ShrU, Num::I64ShrU),
        };
        self.code.push(instr);
        // Shifting right keeps an extended value extended.
        if op == BinOp::Shl {
            self.extend_narrow(int);
        }
        Ok(())
    }

    /// `(a op b, whether it overflowed)`.
    fn push_with_overflow(
        &mut self,
        op: BinOp,
        int: Int,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        if !int.wide() {
            // Exactly in an `i64`: the result overflowed if wrapping it to
            // the width changes it.
            let extend = if int.signed {
                Num::I64ExtendI32S
            } else {
                Num::I64ExtendI32U
            };
            let exact = self.new_local(ValType::I64);
            let result = self.new_local(ValType::I32);
            self.push_operand(lhs)?;
            self.code.push(Instr::Num(extend));
            self.push_operand(rhs)?;
            self.code.push(Instr::Num(extend));
            self.code.push(Instr::Num(match op {
                BinOp::AddWithOverflow => Num::I64Add,
                BinOp::SubWithOverflow => Num::I64Sub,
                _ => Num::I64Mul,
            }));
            self.code.push(Instr::LocalTee(exact));
            self.code.push(Instr::Num(Num::I32WrapI64));
            self.extend_narrow(int);
            self.code.extend([
                Instr::LocalTee(result),
                Instr::LocalGet(result),
                Instr::Num(extend),
                Instr::LocalGet(exact),
                Instr::Num(Num::I64Ne),
            ]);
            return Ok(());
        }
        let [a, b, result] = [(); 3].map(|()| self.new_local(ValType::I64));
        self.push_operand(lhs)?;
        self.code.push(Instr::LocalSet(a));
        self.push_operand(rhs)?;
        self.code.push(Instr::LocalSet(b));
        let get = Instr::LocalGet;
        let num = |num| Instr::Num(num);
        let compute = match op {
            BinOp::AddWithOverflow => Num::I64Add,
            BinOp::SubWithOverflow => Num::I64Sub,
            _ => Num::I64Mul,
        };
        self.code
            .extend([get(a), get(b), num(compute), Instr::LocalTee(result)]);
        let overflowed = match (op, int.signed) {
            // Unsigned: a carry makes the sum smaller than an operand, a
            // borrow means the subtrahend was bigger.
            (BinOp::AddWithOverflow, false) => vec![get(result), get(a), num(Num::I64LtU)],
            (BinOp::SubWithOverflow, false) => vec![get(a), get(b), num(Num::I64LtU)],
            // Signed: the result's sign differs from what both operands'
            // (for a sum) or the minuend's against a subtrahend of the
            // other sign says.
            (BinOp::AddWithOverflow, true) => vec![
                get(a),
                get(result),
                num(Num::I64Xor),
                get(b),
                get(result),
                num(Num::I64Xor),
                num(Num::I64And),
                Instr::I64Const(0),
                num(Num::I64LtS),
            ],
            (BinOp::SubWithOverflow, true) => vec![
                get(a),
                get(b),
                num(Num::I64Xor),
                get(a),
                get(result),
                num(Num::I64Xor),
                num(Num::I64And),
                Instr::I64Const(0),
                num(Num::I64LtS),
            ],
            // A product overflowed if dividing it by one factor does not
            // give the other. The divisor is 1 where dividing would trap
            // (by zero, or `MIN / -1`), and `-1 * MIN` overflows.
            (_, signed) => {
                let min_by_minus_one = self.new_local(ValType::I32);
                let mut code = Vec::new();
                if signed {
                    code.extend([
                        get(a),
                        Instr::I64Const(-1),
                        num(Num::I64Eq),
                        get(b),
                        Instr::I64Const(i64::MIN),
                        num(Num::I64Eq),
                        num(Num::I32And),
                    ]);
                } else {
                    code.push(Instr::I32Const(0));
                }
                code.extend([
                    Instr::LocalTee(min_by_minus_one),
                    // The quotient.
                    get(result),
                    Instr::I64Const(1),
                    get(a),
                    get(a),
                    num(Num::I64Eqz),
                    get(min_by_minus_one),
                    num(Num::I32Or),
                    Instr::Select,
                    num(if signed { Num::I64DivS } else { Num::I64DivU }),
                    get(b),
                    num(Num::I64Ne),
                    get(a),
                    Instr::I64Const(0),
                    num(Num::I64Ne),
                    num(Num::I32And),
                    num(Num::I32Or),
                ]);
                code
            }
        };
        self.code.extend(overflowed);
        Ok(())
    }

    pub fn push_unary(&mut self, op: UnOp, operand: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(operand);
        if op == UnOp::PtrMetadata {
            return Err(Unsupported::new("pointer metadata"));
        }
        if let Some(float) = self.float_of(ty) {
            assert_eq!(op, UnOp::Neg, "`!` is not an operator on floats");
            return self.push_float_neg(float, operand);
        }
        let is_bool = matches!(self.ev.cx.interner.kind(ty), TyKind::Bool);
        let int = self.int_of(ty)?;
        if int.size == 16 {
            return self.push_wide_unary(op, operand);
        }
        match op {
            UnOp::Not if is_bool => {
                self.push_operand(operand)?;
                self.code.push(Instr::Num(Num::I32Eqz));
            }
            UnOp::Not => {
                self.push_operand(operand)?;
                self.code.push(int.constant(-1));
                self.code.push(int.num(Num::I32Xor, Num::I64Xor));
                self.extend_narrow(int);
            }
            UnOp::Neg => {
                self.code.push(int.constant(0));
                self.push_operand(operand)?;
                self.code.push(int.num(Num::I32Sub, Num::I64Sub));
                self.extend_narrow(int);
            }
            UnOp::PtrMetadata => unreachable!("handled above"),
        }
        Ok(())
    }

    pub fn push_cast(
        &mut self,
        kind: CastKind,
        operand: &Operand,
        target: Ty,
    ) -> Result<(), Unsupported> {
        match kind {
            CastKind::IntToInt => {}
            CastKind::IntToFloat | CastKind::FloatToInt | CastKind::FloatToFloat => {
                let target = bluing_mir::mono::instance::monomorphize(self.ev, target, self.substs);
                return self.push_float_cast(kind, operand, target);
            }
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _) => {
                return self.push_reified(operand);
            }
            // The same function, `unsafe` to call.
            CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _) => {
                return self.push_operand(operand);
            }
            CastKind::PtrToPtr
            | CastKind::FnPtrToPtr
            | CastKind::PointerExposeProvenance
            | CastKind::PointerWithExposedProvenance
            | CastKind::PointerCoercion(..) => return Err(Unsupported::new("pointer casts")),
        }
        let source_ty = self.operand_ty(operand);
        let source = self.int_of(source_ty)?;
        let target_ty = bluing_mir::mono::instance::monomorphize(self.ev, target, self.substs);
        let target = self.int_of(target_ty)?;
        if source.size == 16 || target.size == 16 {
            return self.push_wide_cast(source, target, operand);
        }
        self.push_operand(operand)?;
        match (source.wide(), target.wide()) {
            // Widening extends as the source's signedness says.
            (false, true) => self.code.push(Instr::Num(if source.signed {
                Num::I64ExtendI32S
            } else {
                Num::I64ExtendI32U
            })),
            (true, false) => self.code.push(Instr::Num(Num::I32WrapI64)),
            _ => {}
        }
        // Truncating, or changing signedness, may leave the target's
        // width.
        if target.size < 4 {
            self.extend_narrow(target);
        }
        Ok(())
    }
}
