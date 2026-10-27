//! The known-panics lint, as rustc's `KnownPanicsLint`: a constant
//! propagation over a body's runtime MIR that reports, where it knows the
//! values, an arithmetic operation that overflows (`arithmetic_overflow`)
//! and an assertion that fails (`unconditional_panic`: an index out of
//! bounds, a division by zero). It visits each block once, depth first
//! from the start, carrying what it knows from block to block, and a
//! `switchInt` on a known value only to its target; so blocks and their
//! order decide what it finds, which is why it runs on rustc's runtime
//! MIR. rustc runs it on functions and associated constants (free
//! constants and statics are evaluated instead), and on their promoted
//! constants where it makes their runtime MIR (`lint_promoted`).

mod can_const_prop;
mod value;

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic, FileId};
use bluing_hir::body::BodyOwner;
use bluing_hir::hir::Container;
use bluing_ty::ty::{Const, Ty, TyKind};

use self::can_const_prop::{ConstPropMode, can_const_prop};
use self::value::Value;
use crate::interpret::{Evaluator, Immediate, Interp, Op, Scalar, int_text};
use crate::mir::visit::Visitor;
use crate::mir::{
    AssertKind, BasicBlock, BinOp, Body, Constant, ConstantValue, Local, Location, Operand, Place,
    PlaceElem, Rvalue, Statement, StatementKind, Terminator, TerminatorKind, UnOp,
};

/// Runs the lint on `owner`'s runtime MIR `body`, if rustc does (on
/// functions and associated constants); its diagnostics.
pub fn lint_body(ev: &mut Evaluator<'_, '_>, owner: BodyOwner, body: &Body) -> Vec<Diagnostic> {
    let linted = match owner {
        BodyOwner::Fn(_) => true,
        BodyOwner::Const(id) => !matches!(ev.cx.hir.consts[id].container, Container::Module(_)),
        BodyOwner::Static(_) | BodyOwner::AnonConst(_) => false,
    };
    if !linted || ev.is_tainted(owner) {
        return Vec::new();
    }
    let file = crate::check_consts::owner_loc(ev.cx, owner).0;
    let mut interp = Interp::new(ev);
    let modes = can_const_prop(&mut interp, body);
    let mut propagator = ConstPropagator {
        interp,
        body,
        file,
        worklist: vec![BasicBlock(0)],
        visited: vec![false; body.basic_blocks.len()],
        locals: vec![Value::Uninit; body.local_decls.len()],
        written_only_inside_own_block: Vec::new(),
        can_const_prop: modes,
        diagnostics: Vec::new(),
    };
    while let Some(block) = propagator.worklist.pop() {
        if std::mem::replace(&mut propagator.visited[block.index()], true) {
            continue;
        }
        propagator.visit_block(block);
    }
    propagator.diagnostics
}

/// Runs the lint on the runtime MIR of the constants promoted out of
/// `owner`'s body. rustc makes it (and lints it) where something
/// evaluated one of them (a constant's evaluation, the lint on the body
/// itself, code generation) or where it encodes the owner's MIR for other
/// crates (a constant's, a `const fn`'s, and, `encoded`, a reachable
/// generic or `#[inline]` function's). Bluing does not know yet what code
/// generation evaluates; where that decides, a lint the promoted body
/// would get is not supported yet.
pub fn lint_promoted(
    ev: &mut Evaluator<'_, '_>,
    owner: BodyOwner,
    promoted: &[Body],
    encoded: bool,
) -> Vec<Diagnostic> {
    let made = match owner {
        BodyOwner::Fn(id) => {
            ev.cx.hir.functions[id].is_const || encoded || ev.promoted_evaluated(owner)
        }
        BodyOwner::Const(_) | BodyOwner::Static(_) | BodyOwner::AnonConst(_) => true,
    };
    let mut diagnostics = Vec::new();
    for body in promoted {
        diagnostics.extend(lint_body(ev, owner, body));
    }
    if made {
        return diagnostics;
    }
    diagnostics
        .into_iter()
        .map(|d| {
            let name = crate::check_consts::owner_name(ev.cx, owner);
            Diagnostic::new(
                d.file,
                d.range,
                Code::NotYetSupported,
                format!(
                    "{}, in a constant promoted out of `{name}`: whether rustc checks it depends \
                     on what code generation compiles, which is not supported yet",
                    d.message
                ),
            )
        })
        .collect()
}

pub(crate) struct ConstPropagator<'p, 'i, 'e, 'cx> {
    interp: Interp<'i, 'e, 'cx>,
    body: &'p Body,
    file: FileId,
    worklist: Vec<BasicBlock>,
    visited: Vec<bool>,
    locals: Vec<Value>,
    /// The locals propagated only within their block that it assigned.
    written_only_inside_own_block: Vec<Local>,
    can_const_prop: Vec<ConstPropMode>,
    diagnostics: Vec<Diagnostic>,
}

/// Which lint an assertion's failure is.
#[derive(Clone, Copy)]
enum AssertLintKind {
    ArithmeticOverflow,
    UnconditionalPanic,
}

impl ConstPropagator<'_, '_, '_, '_> {
    fn visit_block(&mut self, block: BasicBlock) {
        let body = self.body;
        self.visit_basic_block(block, body.block(block));
        // What is known only within its block goes with it.
        for local in std::mem::take(&mut self.written_only_inside_own_block) {
            self.locals[local.index()] = Value::Uninit;
        }
    }

    fn report(&mut self, location: Location, kind: AssertLintKind, label: String) {
        let block = self.body.block(location.block);
        let range = match block.statements.get(location.statement_index) {
            Some(statement) => statement.source_info.range,
            None => block.terminator().source_info.range,
        };
        let (lint, message) = match kind {
            AssertLintKind::ArithmeticOverflow => (
                Lint::ArithmeticOverflow,
                "this arithmetic operation will overflow",
            ),
            AssertLintKind::UnconditionalPanic => (
                Lint::UnconditionalPanic,
                "this operation will panic at runtime",
            ),
        };
        let diagnostic = Diagnostic::lint(self.file, range, lint, format!("{message}: {label}"));
        if !self.diagnostics.contains(&diagnostic) {
            self.diagnostics.push(diagnostic);
        }
    }

    /// An integer as rustc prints it in these messages.
    fn int_text(&mut self, imm: &Immediate, ty: Ty) -> Option<String> {
        let op = self.op(*imm, ty)?;
        let scalar = self.interp.read_scalar(&op).ok()?;
        let bits = self.interp.scalar_to_bits(scalar).ok()?;
        Some(int_text(&self.interp.ev.cx.interner, ty, bits))
    }

    fn is_integral(&self, ty: Ty) -> bool {
        matches!(
            self.interp.ev.cx.interner.kind(ty),
            TyKind::Int(_) | TyKind::Uint(_)
        )
    }

    /// Negating an integer's minimum overflows.
    fn check_unary_op(&mut self, op: UnOp, arg: &Operand, location: Location) -> Option<()> {
        let (imm, ty) = self.eval_operand(arg)?;
        if op == UnOp::Neg && self.is_integral(ty) {
            // As `0 - arg`.
            let size = self.interp.layout_of(ty).ok()?.size;
            let zero = self.op(Immediate::Scalar(Scalar::from_uint(0, size)), ty)?;
            let arg_op = self.op(imm, ty)?;
            let overflowed = self.overflowed(BinOp::SubWithOverflow, &zero, &arg_op)?;
            if overflowed {
                let text = self.int_text(&imm, ty)?;
                let label = format!("attempt to negate `{text}`, which would overflow");
                self.report(location, AssertLintKind::ArithmeticOverflow, label);
                return None;
            }
        }
        Some(())
    }

    /// Whether `op` (one of the `WithOverflow` forms) overflows.
    fn overflowed(&mut self, op: BinOp, left: &Op, right: &Op) -> Option<bool> {
        match self.interp.binary_op(op, left, right).ok()? {
            Immediate::ScalarPair(_, overflowed) => {
                Some(self.interp.scalar_to_bits(overflowed).ok()? != 0)
            }
            _ => None,
        }
    }

    /// A shift by at least its width, even with an unknown left side, and
    /// an addition, subtraction or multiplication that overflows.
    fn check_binary_op(
        &mut self,
        op: BinOp,
        left: &Operand,
        right: &Operand,
        location: Location,
    ) -> Option<()> {
        let r = self.eval_operand(right);
        let l = self.eval_operand(left);
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let (r_imm, r_ty) = r?;
            let left_ty = left.ty(&self.body.local_decls, &mut self.interp.ev.cx.interner);
            let left_size = self.interp.layout_of(left_ty).ok()?.size;
            let r_op = self.op(r_imm, r_ty)?;
            let r_bits = self
                .interp
                .read_scalar(&r_op)
                .ok()
                .and_then(|scalar| self.interp.scalar_to_bits(scalar).ok());
            if r_bits.is_some_and(|bits| bits >= u128::from(left_size * 8)) {
                let amount = self.int_text(&r_imm, r_ty)?;
                let direction = if op == BinOp::Shl { "left" } else { "right" };
                let label =
                    format!("attempt to shift {direction} by `{amount}`, which would overflow");
                self.report(location, AssertLintKind::ArithmeticOverflow, label);
                return None;
            }
        }
        let op = match op {
            BinOp::Add => BinOp::AddWithOverflow,
            BinOp::Sub => BinOp::SubWithOverflow,
            BinOp::Mul => BinOp::MulWithOverflow,
            other => other,
        };
        let symbol = match op {
            BinOp::AddWithOverflow => "+",
            BinOp::SubWithOverflow => "-",
            BinOp::MulWithOverflow => "*",
            _ => return Some(()),
        };
        if let (Some((l_imm, l_ty)), Some((r_imm, r_ty))) = (l, r)
            && self.is_integral(l_ty)
        {
            let l_op = self.op(l_imm, l_ty)?;
            let r_op = self.op(r_imm, r_ty)?;
            if self.overflowed(op, &l_op, &r_op)? {
                let (l_text, r_text) = (self.int_text(&l_imm, l_ty)?, self.int_text(&r_imm, r_ty)?);
                let label = format!(
                    "attempt to compute `{l_text} {symbol} {r_text}`, which would overflow"
                );
                self.report(location, AssertLintKind::ArithmeticOverflow, label);
                return None;
            }
        }
        Some(())
    }

    /// The checks before an assignment of `rvalue`; `None` when its value
    /// is not to be propagated.
    fn check_rvalue(&mut self, rvalue: &Rvalue, location: Location) -> Option<()> {
        match rvalue {
            Rvalue::UnaryOp(op, arg) => self.check_unary_op(*op, arg, location)?,
            Rvalue::BinaryOp(op, operands) => {
                self.check_binary_op(*op, &operands.0, &operands.1, location)?;
            }
            // What is borrowed may change through the reference.
            Rvalue::RawPtr(_, place) | Rvalue::Ref(_, place) => {
                self.remove_const(place.local);
                return None;
            }
            Rvalue::Aggregate(..)
            | Rvalue::Use(..)
            | Rvalue::CopyForDeref(_)
            | Rvalue::Repeat(..)
            | Rvalue::Cast(..)
            | Rvalue::Discriminant(_) => {}
        }
        if self.rvalue_has_param(rvalue) {
            return None;
        }
        Some(())
    }

    /// An assertion known to fail: an index out of bounds, a division by
    /// zero or overflowing (the other overflows are the operators').
    fn check_assertion(
        &mut self,
        expected: bool,
        msg: &AssertKind,
        cond: &Operand,
        location: Location,
    ) {
        let Some((imm, ty)) = self.eval_operand(cond) else {
            return;
        };
        let Some(op) = self.op(imm, ty) else {
            return;
        };
        let Some(value) = (self.interp.read_scalar(&op).ok())
            .and_then(|scalar| self.interp.scalar_to_bits(scalar).ok())
        else {
            return;
        };
        if (value != 0) == expected {
            return;
        }
        if let Some(place) = cond.place() {
            self.remove_const(place.local);
        }
        let int = |this: &mut Self, operand: &Operand| {
            this.eval_operand(operand)
                .and_then(|(imm, ty)| this.int_text(&imm, ty))
                .unwrap_or_else(|| "_".to_owned())
        };
        let label = match msg {
            AssertKind::DivisionByZero(operand) => {
                format!("attempt to divide `{}` by zero", int(self, operand))
            }
            AssertKind::RemainderByZero(operand) => format!(
                "attempt to calculate the remainder of `{}` with a divisor of zero",
                int(self, operand)
            ),
            AssertKind::Overflow(op @ (BinOp::Div | BinOp::Rem), lhs, rhs) => {
                let symbol = if *op == BinOp::Div { "/" } else { "%" };
                let (lhs, rhs) = (int(self, lhs), int(self, rhs));
                format!("attempt to compute `{lhs} {symbol} {rhs}`, which would overflow")
            }
            AssertKind::BoundsCheck { len, index } => {
                let number = |this: &mut Self, operand: &Operand| {
                    this.eval_operand(operand)
                        .and_then(|(imm, ty)| {
                            let op = this.op(imm, ty)?;
                            let scalar = this.interp.read_scalar(&op).ok()?;
                            this.interp.scalar_to_bits(scalar).ok()
                        })
                        .map_or_else(|| "_".to_owned(), |bits| bits.to_string())
                };
                let (len, index) = (number(self, len), number(self, index));
                format!("index out of bounds: the length is {len} but the index is {index}")
            }
            AssertKind::Overflow(..) | AssertKind::OverflowNeg(_) => return,
        };
        self.report(location, AssertLintKind::UnconditionalPanic, label);
    }

    fn ty_has_param(&self, ty: Ty) -> bool {
        let mut found = false;
        bluing_typeck::visit_ty(&self.interp.ev.cx.interner, ty, &mut |kind| {
            if matches!(
                kind,
                TyKind::Param(_) | TyKind::Alias(_) | TyKind::Array(_, Const::Param(_))
            ) {
                found = true;
            }
        });
        found
    }

    fn substs_have_param(&self, substs: bluing_ty::ty::Substs) -> bool {
        use bluing_ty::ty::GenericArg;
        (self.interp.ev.cx.interner.args(substs).to_vec().into_iter()).any(|arg| match arg {
            GenericArg::Ty(ty) => self.ty_has_param(ty),
            GenericArg::Const(Const::Param(_)) => true,
            _ => false,
        })
    }

    fn constant_has_param(&self, constant: &Constant) -> bool {
        self.ty_has_param(constant.ty)
            || match constant.value {
                ConstantValue::Unevaluated { substs, .. }
                | ConstantValue::Promoted { substs, .. } => self.substs_have_param(substs),
                ConstantValue::Ty(value) => matches!(value, Const::Param(_)),
                _ => false,
            }
    }

    fn place_has_param(&self, place: &Place) -> bool {
        (place.projection.iter())
            .any(|elem| matches!(elem, PlaceElem::Field(_, ty) if self.ty_has_param(*ty)))
    }

    fn operand_has_param(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_has_param(place),
            Operand::Constant(constant) => self.constant_has_param(constant),
        }
    }

    /// Whether the types and constants `rvalue` names mention generic
    /// parameters (rustc's `has_param`).
    fn rvalue_has_param(&self, rvalue: &Rvalue) -> bool {
        match rvalue {
            Rvalue::Use(operand, _) | Rvalue::UnaryOp(_, operand) => {
                self.operand_has_param(operand)
            }
            Rvalue::Repeat(operand, count) => {
                self.operand_has_param(operand) || matches!(count, Const::Param(_))
            }
            Rvalue::Cast(_, operand, ty) => {
                self.operand_has_param(operand) || self.ty_has_param(*ty)
            }
            Rvalue::BinaryOp(_, operands) => {
                self.operand_has_param(&operands.0) || self.operand_has_param(&operands.1)
            }
            Rvalue::Aggregate(kind, operands) => {
                let kind_has_param = match &**kind {
                    crate::mir::AggregateKind::Array(ty) => self.ty_has_param(*ty),
                    crate::mir::AggregateKind::Tuple => false,
                    crate::mir::AggregateKind::Adt { substs, .. } => {
                        self.substs_have_param(*substs)
                    }
                };
                kind_has_param
                    || operands
                        .iter()
                        .any(|operand| self.operand_has_param(operand))
            }
            Rvalue::Ref(_, place)
            | Rvalue::RawPtr(_, place)
            | Rvalue::Discriminant(place)
            | Rvalue::CopyForDeref(place) => self.place_has_param(place),
        }
    }
}

impl Visitor for ConstPropagator<'_, '_, '_, '_> {
    fn visit_constant(&mut self, constant: &Constant, _: Location) {
        self.eval_constant(constant);
    }

    fn visit_assign(&mut self, place: &Place, rvalue: &Rvalue, location: Location) {
        self.super_assign(place, rvalue, location);
        if self.check_rvalue(rvalue, location).is_none() || place.is_indirect() {
            return;
        }

        match self.can_const_prop[place.local.index()] {
            ConstPropMode::NoPropagation => {}
            ConstPropMode::OnlyInsideOwnBlock | ConstPropMode::FullConstProp => {
                // What propagation cannot know, it forgets, whole.
                if self.eval_rvalue(rvalue, place).is_none() {
                    self.remove_const(place.local);
                }
            }
        }
    }

    fn visit_statement(&mut self, statement: &Statement, location: Location) {
        self.super_statement(statement, location);
        if let StatementKind::StorageLive(local) | StatementKind::StorageDead(local) =
            statement.kind
        {
            self.remove_const(local);
        }
    }

    fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
        self.super_terminator(terminator, location);
        match &terminator.kind {
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                ..
            } => self.check_assertion(*expected, msg, cond, location),
            // A switch on a known value goes only where it goes.
            TerminatorKind::SwitchInt { discr, targets } => {
                if let Some((imm, ty)) = self.eval_operand(discr)
                    && let Some(op) = self.op(imm, ty)
                    && let Some(bits) = (self.interp.read_scalar(&op).ok())
                        .and_then(|scalar| self.interp.scalar_to_bits(scalar).ok())
                {
                    let target = (targets.values.iter())
                        .find(|&&(value, _)| value == bits)
                        .map_or(targets.otherwise, |&(_, target)| target);
                    self.worklist.push(target);
                    return;
                }
            }
            _ => {}
        }
        self.worklist.extend(terminator.kind.successors());
    }
}
