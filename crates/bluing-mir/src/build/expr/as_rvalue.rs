//! Expressions as rvalues: operators with their overflow checks, casts,
//! aggregates.

use bluing_base::TextRange;
use bluing_hir::body::{ArithOp, CmpOp};
use bluing_ty::layout::{int_bits, uint_bits};
use bluing_ty::ty::{Const, IntTy, Mutability, Ty, TyKind, UintTy};
use bluing_typeck::PointerCoercion;

use super::as_operand::NeedsTemporary;
use super::{Category, RvalueFunc};
use crate::build::{BlockAnd, BlockAndExt, Builder, unpack};
use crate::mir::{
    AggregateKind, AssertKind, BasicBlock, BinOp, CastKind, CoercionSource, Constant,
    ConstantValue, Operand, Place, PlaceElem, Rvalue, TerminatorKind, UnOp, UnwindAction,
    WithRetag,
};
use crate::scope::Scope;
use crate::thir::{ExprId, ExprKind, UnaryOp};

impl Builder<'_, '_> {
    /// `expr` as an rvalue whose temporaries live in the innermost scope.
    pub(in crate::build) fn as_local_rvalue(
        &mut self,
        block: BasicBlock,
        expr: ExprId,
    ) -> BlockAnd<Rvalue> {
        let scope = self.local_scope();
        self.as_rvalue(block, Some(scope), expr)
    }

    pub(in crate::build) fn as_rvalue(
        &mut self,
        mut block: BasicBlock,
        scope: Option<Scope>,
        expr_id: ExprId,
    ) -> BlockAnd<Rvalue> {
        let expr = &self.thir.exprs[expr_id];
        let (ty, range) = (expr.ty, expr.range);
        match &expr.kind {
            &ExprKind::Scope {
                scope: region_scope,
                value,
                lint_level,
            } => self.in_scope(region_scope, lint_level, |this| {
                this.as_rvalue(block, scope, value)
            }),
            &ExprKind::Repeat { value, count } => {
                if count == Const::Value(0) {
                    self.build_zero_repeat(block, value, scope, range)
                } else {
                    let operand =
                        unpack!(block = self.as_operand(block, scope, value, NeedsTemporary::No));
                    block.and(Rvalue::Repeat(operand, count))
                }
            }
            &ExprKind::Binary { op, lhs, rhs } => {
                let lhs =
                    unpack!(block = self.as_operand(block, scope, lhs, NeedsTemporary::Maybe));
                let rhs = unpack!(block = self.as_operand(block, scope, rhs, NeedsTemporary::No));
                self.build_binary_op(block, arith_op(op), range, ty, lhs, rhs)
            }
            &ExprKind::Compare { op, lhs, rhs } => {
                let lhs =
                    unpack!(block = self.as_operand(block, scope, lhs, NeedsTemporary::Maybe));
                let rhs = unpack!(block = self.as_operand(block, scope, rhs, NeedsTemporary::No));
                self.build_binary_op(block, cmp_op(op), range, ty, lhs, rhs)
            }
            &ExprKind::Unary { op, arg } => {
                let arg = unpack!(block = self.as_operand(block, scope, arg, NeedsTemporary::No));
                let op = match op {
                    UnaryOp::Not => UnOp::Not,
                    UnaryOp::Neg => UnOp::Neg,
                };
                // `-MIN` overflows.
                if op == UnOp::Neg
                    && let TyKind::Int(int) = *self.cx.interner.kind(ty)
                {
                    let bool_ty = self.cx.interner.bool();
                    let min = self.minval_literal(ty, int);
                    let is_min = self.temp(bool_ty, range);
                    let compare = Rvalue::BinaryOp(BinOp::Eq, Box::new((arg.to_copy(), min)));
                    self.cfg
                        .push_assign(block, self.source_info(range), is_min.clone(), compare);
                    let msg = AssertKind::OverflowNeg(arg.to_copy());
                    block = self.assert(block, Operand::Move(is_min), false, msg, range);
                }
                block.and(Rvalue::UnaryOp(op, arg))
            }
            &ExprKind::Cast { source } => {
                let source_ty = self.thir.exprs[source].ty;
                // An enum cast is of its discriminant.
                let (operand, from) = if let TyKind::Adt(bluing_ty::ty::AdtId::Enum(_), _) =
                    self.cx.interner.kind(source_ty)
                {
                    let isize = self.cx.interner.intern(TyKind::Int(IntTy::Isize));
                    let temp = unpack!(block = self.as_temp(block, scope, source, Mutability::Not));
                    let source_range = self.thir.exprs[source].range;
                    let discr = self.temp(isize, source_range);
                    let rvalue = Rvalue::Discriminant(Place::local(temp));
                    self.cfg
                        .push_assign(block, self.source_info(range), discr.clone(), rvalue);
                    (Operand::Move(discr), isize)
                } else {
                    let operand =
                        unpack!(block = self.as_operand(block, scope, source, NeedsTemporary::No));
                    (operand, source_ty)
                };
                let kind = self.mir_cast_kind(from, ty);
                block.and(Rvalue::Cast(kind, operand, ty))
            }
            &ExprKind::PointerCoercion {
                cast,
                source,
                is_from_as_cast,
            } => {
                let operand =
                    unpack!(block = self.as_operand(block, scope, source, NeedsTemporary::No));
                let source = if is_from_as_cast {
                    CoercionSource::AsCast
                } else {
                    CoercionSource::Implicit
                };
                block.and(Rvalue::Cast(
                    CastKind::PointerCoercion(cast, source),
                    operand,
                    ty,
                ))
            }
            ExprKind::Array { fields } => {
                let element = match self.cx.interner.kind(ty) {
                    TyKind::Array(element, _) => *element,
                    other => unreachable!("an array expression of type {other:?}"),
                };
                let fields = fields.clone();
                let operands = fields
                    .into_iter()
                    .map(|field| {
                        unpack!(block = self.as_operand(block, scope, field, NeedsTemporary::Maybe))
                    })
                    .collect();
                block.and(Rvalue::Aggregate(
                    Box::new(AggregateKind::Array(element)),
                    operands,
                ))
            }
            ExprKind::Tuple { fields } => {
                let fields = fields.clone();
                let operands = fields
                    .into_iter()
                    .map(|field| {
                        unpack!(block = self.as_operand(block, scope, field, NeedsTemporary::Maybe))
                    })
                    .collect();
                block.and(Rvalue::Aggregate(Box::new(AggregateKind::Tuple), operands))
            }
            ExprKind::Assign { .. } | ExprKind::AssignOp { .. } => {
                block = self.stmt_expr(block, expr_id, None).into_block();
                let unit = self.cx.interner.unit();
                block.and(Rvalue::Use(
                    Operand::Constant(Box::new(Constant {
                        ty: unit,
                        value: ConstantValue::ZeroSized,
                    })),
                    WithRetag::Yes,
                ))
            }
            ExprKind::Literal { .. }
            | ExprKind::NonHirLiteral { .. }
            | ExprKind::NamedConst { .. }
            | ExprKind::ZstLiteral
            | ExprKind::ConstParam { .. }
            | ExprKind::StaticRef { .. } => {
                let constant = self.as_constant(expr_id);
                block.and(Rvalue::Use(
                    Operand::Constant(Box::new(constant)),
                    WithRetag::Yes,
                ))
            }
            kind => {
                // No rvalue of its own: an operand.
                debug_assert!(!matches!(
                    Category::of(kind),
                    Some(Category::Rvalue(RvalueFunc::AsRvalue) | Category::Constant)
                ));
                let operand =
                    unpack!(block = self.as_operand(block, scope, expr_id, NeedsTemporary::No));
                block.and(Rvalue::Use(operand, WithRetag::Yes))
            }
        }
    }

    /// `lhs op rhs` of type `ty`, with the checks that panic on overflow,
    /// division by zero and too large shifts.
    pub(in crate::build) fn build_binary_op(
        &mut self,
        mut block: BasicBlock,
        op: BinOp,
        range: TextRange,
        ty: Ty,
        lhs: Operand,
        rhs: Operand,
    ) -> BlockAnd<Rvalue> {
        let bool_ty = self.cx.interner.bool();
        let kind = self.cx.interner.kind(ty).clone();
        let is_integral = matches!(kind, TyKind::Int(_) | TyKind::Uint(_));
        let rvalue = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if is_integral => {
                let pair = self.cx.interner.ty_list(vec![ty, bool_ty]);
                let pair = self.cx.interner.intern(TyKind::Tuple(pair));
                let result = self.temp(pair, range);
                let with_overflow = match op {
                    BinOp::Add => BinOp::AddWithOverflow,
                    BinOp::Sub => BinOp::SubWithOverflow,
                    _ => BinOp::MulWithOverflow,
                };
                let operands = Box::new((lhs.to_copy(), rhs.to_copy()));
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    result.clone(),
                    Rvalue::BinaryOp(with_overflow, operands),
                );
                let value = result.project(PlaceElem::Field(0, ty));
                let overflowed = result.project(PlaceElem::Field(1, bool_ty));
                let msg = AssertKind::Overflow(op, lhs, rhs);
                block = self.assert(block, Operand::Move(overflowed), false, msg, range);
                Rvalue::Use(Operand::Move(value), WithRetag::Yes)
            }
            BinOp::Shl | BinOp::Shr if is_integral => {
                // In range when `rhs < bits`, compared unsigned: a negative
                // `rhs` becomes at least 128 that way, too large for every
                // type.
                let lhs_bits = match kind {
                    TyKind::Int(int) => int_bits(int),
                    TyKind::Uint(uint) => uint_bits(uint),
                    _ => unreachable!("checked above"),
                };
                let rhs_ty = self.operand_ty(&rhs);
                let (unsigned_rhs, unsigned_ty) = match self.cx.interner.kind(rhs_ty).clone() {
                    TyKind::Uint(_) => (rhs.to_copy(), rhs_ty),
                    TyKind::Int(int) => {
                        let uint = self.cx.interner.intern(TyKind::Uint(unsigned(int)));
                        let temp = self.temp(uint, range);
                        let cast = Rvalue::Cast(CastKind::IntToInt, rhs.to_copy(), uint);
                        self.cfg
                            .push_assign(block, self.source_info(range), temp.clone(), cast);
                        (Operand::Move(temp), uint)
                    }
                    other => unreachable!("a shift by {other:?}"),
                };
                let bits = Operand::Constant(Box::new(Constant {
                    ty: unsigned_ty,
                    value: ConstantValue::Scalar(u128::from(lhs_bits)),
                }));
                let in_bounds = self.temp(bool_ty, range);
                let compare = Rvalue::BinaryOp(BinOp::Lt, Box::new((unsigned_rhs, bits)));
                self.cfg
                    .push_assign(block, self.source_info(range), in_bounds.clone(), compare);
                let msg = AssertKind::Overflow(op, lhs.to_copy(), rhs.to_copy());
                block = self.assert(block, Operand::Move(in_bounds), true, msg, range);
                Rvalue::BinaryOp(op, Box::new((lhs, rhs)))
            }
            BinOp::Div | BinOp::Rem if is_integral => {
                // Always checked: dividing by zero, and `MIN / -1`.
                let zero_err = if op == BinOp::Div {
                    AssertKind::DivisionByZero(lhs.to_copy())
                } else {
                    AssertKind::RemainderByZero(lhs.to_copy())
                };
                let overflow_err = AssertKind::Overflow(op, lhs.to_copy(), rhs.to_copy());
                let is_zero = self.temp(bool_ty, range);
                let zero = scalar_operand(ty, 0);
                let compare = Rvalue::BinaryOp(BinOp::Eq, Box::new((rhs.to_copy(), zero)));
                self.cfg
                    .push_assign(block, self.source_info(range), is_zero.clone(), compare);
                block = self.assert(block, Operand::Move(is_zero), false, zero_err, range);
                if let TyKind::Int(int) = kind {
                    let neg_1 = scalar_operand(ty, mask(int_bits(int)));
                    let min = self.minval_literal(ty, int);
                    let is_neg_1 = self.temp(bool_ty, range);
                    let is_min = self.temp(bool_ty, range);
                    let overflowed = self.temp(bool_ty, range);
                    let compare = Rvalue::BinaryOp(BinOp::Eq, Box::new((rhs.to_copy(), neg_1)));
                    self.cfg
                        .push_assign(block, self.source_info(range), is_neg_1.clone(), compare);
                    let compare = Rvalue::BinaryOp(BinOp::Eq, Box::new((lhs.to_copy(), min)));
                    self.cfg
                        .push_assign(block, self.source_info(range), is_min.clone(), compare);
                    let both = Rvalue::BinaryOp(
                        BinOp::BitAnd,
                        Box::new((Operand::Move(is_neg_1), Operand::Move(is_min))),
                    );
                    self.cfg
                        .push_assign(block, self.source_info(range), overflowed.clone(), both);
                    block =
                        self.assert(block, Operand::Move(overflowed), false, overflow_err, range);
                }
                Rvalue::BinaryOp(op, Box::new((lhs, rhs)))
            }
            _ => Rvalue::BinaryOp(op, Box::new((lhs, rhs))),
        };
        block.and(rvalue)
    }

    /// `[value; 0]`: no element, but a value that is not a constant is
    /// still evaluated, and dropped.
    fn build_zero_repeat(
        &mut self,
        mut block: BasicBlock,
        value: ExprId,
        scope: Option<Scope>,
        range: TextRange,
    ) -> BlockAnd<Rvalue> {
        let element = self.thir.exprs[value].ty;
        if !self.is_constant_value(value) {
            let operand = unpack!(block = self.as_operand(block, scope, value, NeedsTemporary::No));
            if let Operand::Move(to_drop) = &operand {
                let success = self.cfg.start_new_block();
                self.cfg.terminate(
                    block,
                    self.source_info(range),
                    TerminatorKind::Drop {
                        place: to_drop.clone(),
                        target: success,
                        unwind: UnwindAction::Continue,
                        replace: false,
                    },
                );
                self.diverge_from(block);
                block = success;
            }
            self.record_operands_moved([&operand]);
        }
        block.and(Rvalue::Aggregate(
            Box::new(AggregateKind::Array(element)),
            Vec::new(),
        ))
    }

    /// Whether `expr` is a constant, under uses, unsizing and scopes.
    fn is_constant_value(&self, mut expr: ExprId) -> bool {
        loop {
            match &self.thir.exprs[expr].kind {
                &ExprKind::Use { source }
                | &ExprKind::PointerCoercion {
                    cast: PointerCoercion::Unsize,
                    source,
                    ..
                }
                | &ExprKind::Scope { value: source, .. } => expr = source,
                kind => return Category::of(kind) == Some(Category::Constant),
            }
        }
    }

    /// The smallest value of the signed integer type `ty`.
    fn minval_literal(&mut self, ty: Ty, int: IntTy) -> Operand {
        scalar_operand(ty, 1 << (int_bits(int) - 1))
    }

    pub(in crate::build) fn operand_ty(&mut self, operand: &Operand) -> Ty {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
            Operand::Constant(constant) => constant.ty,
        }
    }

    /// The MIR cast from `from` to `to`, as rustc picks it from the types.
    fn mir_cast_kind(&self, from: Ty, to: Ty) -> CastKind {
        #[derive(PartialEq)]
        enum CastTy {
            Int,
            Float,
            FnPtr,
            Ptr,
        }
        let cast_ty = |ty: Ty| match self.cx.interner.kind(ty) {
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char => CastTy::Int,
            TyKind::Float(_) => CastTy::Float,
            TyKind::FnPtr(_) => CastTy::FnPtr,
            TyKind::RawPtr(..) => CastTy::Ptr,
            other => unreachable!("a cast of {other:?}"),
        };
        match (cast_ty(from), cast_ty(to)) {
            (CastTy::Ptr | CastTy::FnPtr, CastTy::Int) => CastKind::PointerExposeProvenance,
            (CastTy::Int, CastTy::Ptr) => CastKind::PointerWithExposedProvenance,
            (CastTy::FnPtr, CastTy::Ptr) => CastKind::FnPtrToPtr,
            (CastTy::Ptr, CastTy::Ptr) => CastKind::PtrToPtr,
            (CastTy::Int, CastTy::Int) => CastKind::IntToInt,
            (CastTy::Float, CastTy::Int) => CastKind::FloatToInt,
            (CastTy::Int, CastTy::Float) => CastKind::IntToFloat,
            (CastTy::Float, CastTy::Float) => CastKind::FloatToFloat,
            _ => unreachable!("type checking allowed only valid casts"),
        }
    }
}

/// A scalar constant of type `ty`.
fn scalar_operand(ty: Ty, bits: u128) -> Operand {
    Operand::Constant(Box::new(Constant {
        ty,
        value: ConstantValue::Scalar(bits),
    }))
}

/// Every bit of a `bits`-wide integer set: `-1`.
fn mask(bits: u32) -> u128 {
    if bits == 128 {
        u128::MAX
    } else {
        (1 << bits) - 1
    }
}

fn unsigned(int: IntTy) -> UintTy {
    match int {
        IntTy::I8 => UintTy::U8,
        IntTy::I16 => UintTy::U16,
        IntTy::I32 => UintTy::U32,
        IntTy::I64 => UintTy::U64,
        IntTy::I128 => UintTy::U128,
        IntTy::Isize => UintTy::Usize,
    }
}

pub(in crate::build) fn arith_op(op: ArithOp) -> BinOp {
    match op {
        ArithOp::Add => BinOp::Add,
        ArithOp::Sub => BinOp::Sub,
        ArithOp::Mul => BinOp::Mul,
        ArithOp::Div => BinOp::Div,
        ArithOp::Rem => BinOp::Rem,
        ArithOp::BitAnd => BinOp::BitAnd,
        ArithOp::BitOr => BinOp::BitOr,
        ArithOp::BitXor => BinOp::BitXor,
        ArithOp::Shl => BinOp::Shl,
        ArithOp::Shr => BinOp::Shr,
    }
}

fn cmp_op(op: CmpOp) -> BinOp {
    match op {
        CmpOp::Eq => BinOp::Eq,
        CmpOp::Ne => BinOp::Ne,
        CmpOp::Lt => BinOp::Lt,
        CmpOp::Le => BinOp::Le,
        CmpOp::Gt => BinOp::Gt,
        CmpOp::Ge => BinOp::Ge,
    }
}
