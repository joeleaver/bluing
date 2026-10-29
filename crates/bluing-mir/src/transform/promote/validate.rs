//! Which candidates can be promoted, as rustc's `Validator`: the borrowed
//! temporary, and every temporary its value is computed from, must be
//! promotable, and so must the borrow.

use crate::mir::Spanned;
use rustc_hash::FxHashSet;

use bluing_ty::ty::{CallableId, Const, TyKind};
use bluing_typeck::BodyEnv;

use super::{StmtOrTerm, TempState, assigned_rvalue, stmt_at};
use crate::check_consts::qualifs::{self, HasMutInterior, NeedsDrop, Qualif};
use crate::check_consts::{ConstContext, ConstCx};
use crate::interpret::Evaluator;
use crate::mir::{
    BasicBlock, BinOp, Body, BorrowKind, CastKind, ConstantValue, Local, Location, MutBorrowKind,
    Operand, Place, PlaceElem, Rvalue, START_BLOCK, TerminatorKind, WithRetag,
};

struct Unpromotable;

/// Decides which candidates can be promoted.
struct Validator<'v, 'e, 'cx> {
    ev: &'v mut Evaluator<'e, 'cx>,
    env: &'v mut BodyEnv,
    body: &'v Body,
    const_kind: Option<ConstContext>,
    temps: &'v mut [TempState],
    /// The blocks every evaluation that finishes goes through, once found.
    promotion_safe_blocks: Option<FxHashSet<BasicBlock>>,
}

/// The candidates of `body` that can be promoted; `temps` learns which
/// temporaries were validated.
pub fn validate_candidates(
    ev: &mut Evaluator<'_, '_>,
    env: &mut BodyEnv,
    body: &Body,
    temps: &mut [TempState],
    candidates: Vec<Location>,
) -> Vec<Location> {
    let const_kind = crate::check_consts::const_context(ev.cx.hir, body.owner.body());
    let mut validator = Validator {
        ev,
        env,
        body,
        const_kind,
        temps,
        promotion_safe_blocks: None,
    };
    candidates
        .into_iter()
        .filter(|&candidate| validator.validate_candidate(candidate).is_ok())
        .collect()
}

/// Whether `local`, a temporary, has qualif `Q` by what was assigned to it.
fn qualif_local<Q: Qualif>(ccx: &mut ConstCx<'_, '_>, temps: &[TempState], local: Local) -> bool {
    let TempState::Defined { location, .. } = temps[local.index()] else {
        return false;
    };
    match stmt_at(ccx.body, location) {
        StmtOrTerm::Statement(statement) => {
            let rvalue = assigned_rvalue(statement);
            let mut in_local =
                |ccx: &mut ConstCx<'_, '_>, local| qualif_local::<Q>(ccx, temps, local);
            qualifs::in_rvalue::<Q>(ccx, &mut in_local, rvalue)
        }
        // A call's result, of which only the type is known.
        StmtOrTerm::Terminator(_) => {
            let ty = ccx.body.local(local).ty;
            Q::in_any_value_of_ty(ccx, ty)
        }
    }
}

impl Validator<'_, '_, '_> {
    fn validate_candidate(&mut self, candidate: Location) -> Result<(), Unpromotable> {
        let StmtOrTerm::Statement(statement) = stmt_at(self.body, candidate) else {
            unreachable!("a candidate is a statement");
        };
        let Rvalue::Ref(kind, place) = assigned_rvalue(statement) else {
            unreachable!("a candidate is a borrow");
        };
        // Only the local is promoted (a borrow of a part of it borrows that
        // part of the promoted value), so it must be promotable.
        self.validate_local(place.local)?;
        self.validate_ref(*kind, place)?;
        // Nothing behind a dereference.
        if place.projection.contains(&PlaceElem::Deref) {
            return Err(Unpromotable);
        }
        Ok(())
    }

    fn qualif_local<Q: Qualif>(&mut self, local: Local) -> bool {
        let mut ccx = ConstCx {
            cx: &mut *self.ev.cx,
            q: &mut *self.ev.q,
            env: &mut *self.env,
            body: self.body,
            const_kind: self.const_kind,
        };
        qualif_local::<Q>(&mut ccx, self.temps, local)
    }

    fn validate_local(&mut self, local: Local) -> Result<(), Unpromotable> {
        let TempState::Defined {
            location,
            uses,
            validated,
        } = self.temps[local.index()]
        else {
            return Err(Unpromotable);
        };
        // A promoted value is never dropped.
        if self.qualif_local::<NeedsDrop>(local) {
            return Err(Unpromotable);
        }
        if validated {
            return Ok(());
        }
        let result = match stmt_at(self.body, location) {
            StmtOrTerm::Statement(statement) => self.validate_rvalue(assigned_rvalue(statement)),
            StmtOrTerm::Terminator(terminator) => match &terminator.kind {
                TerminatorKind::Call { func, args, .. } => {
                    self.validate_call(func, args, location.block)
                }
                other => unreachable!("{other:?} defines a temporary"),
            },
        };
        self.temps[local.index()] = match result {
            Ok(()) => TempState::Defined {
                location,
                uses,
                validated: true,
            },
            Err(Unpromotable) => TempState::Unpromotable,
        };
        result
    }

    fn validate_place(&mut self, place: &Place) -> Result<(), Unpromotable> {
        let Some((elem, base)) = place.projection.split_last() else {
            return self.validate_local(place.local);
        };
        let base = Place {
            local: place.local,
            projection: base.to_vec(),
        };
        match *elem {
            PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => {}
            PlaceElem::Downcast(_) => return Err(Unpromotable),
            // A static used by value is read through its reference, which
            // only a static may promote.
            PlaceElem::Deref => {
                let is_static_ref = base.as_local().is_some_and(|local| {
                    self.defined_constant(local)
                        .is_some_and(|value| matches!(value, ConstantValue::StaticRef(_)))
                });
                if !is_static_ref || self.const_kind != Some(ConstContext::Static) {
                    return Err(Unpromotable);
                }
            }
            // Only an index known to be in bounds of an array.
            PlaceElem::Index(local) => {
                let index = self
                    .defined_constant(local)
                    .and_then(|value| self.eval_scalar(&value));
                let base_ty = base.ty(&self.body.local_decls, &mut self.ev.cx.interner).ty;
                let len = match self.ev.cx.interner.kind(base_ty) {
                    TyKind::Array(_, Const::Value(len)) => Some(*len),
                    _ => None,
                };
                match (index, len) {
                    (Some(index), Some(len)) if index < len => self.validate_local(local)?,
                    _ => return Err(Unpromotable),
                }
            }
            // (Bluing has no unions, whose fields are never promoted.)
            PlaceElem::Field(..) => {}
        }
        self.validate_place(&base)
    }

    /// The constant temporary `local` is assigned, if it is one.
    fn defined_constant(&self, local: Local) -> Option<ConstantValue> {
        let TempState::Defined { location, .. } = self.temps[local.index()] else {
            return None;
        };
        let StmtOrTerm::Statement(statement) = stmt_at(self.body, location) else {
            return None;
        };
        match assigned_rvalue(statement) {
            Rvalue::Use(Operand::Constant(constant), _) => Some(constant.value.clone()),
            _ => None,
        }
    }

    /// The bits of a constant's value, if it can be known now: a value, or
    /// a constant item's that does not depend on generic parameters (and
    /// evaluates).
    fn eval_scalar(&mut self, value: &ConstantValue) -> Option<u128> {
        self.ev.try_eval_scalar(value)
    }

    fn validate_operand(&mut self, operand: &Operand) -> Result<(), Unpromotable> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.validate_place(place),
            // Only a static may point to another.
            Operand::Constant(constant) => match constant.value {
                ConstantValue::StaticRef(_) if self.const_kind != Some(ConstContext::Static) => {
                    Err(Unpromotable)
                }
                _ => Ok(()),
            },
        }
    }

    fn validate_ref(&mut self, kind: BorrowKind, place: &Place) -> Result<(), Unpromotable> {
        match kind {
            BorrowKind::Fake(_) => return Err(Unpromotable),
            BorrowKind::Shared => {
                if self.qualif_local::<HasMutInterior>(place.local) {
                    return Err(Unpromotable);
                }
            }
            // Only `&mut []`, which no write can change.
            BorrowKind::Mut {
                kind: MutBorrowKind::Default | MutBorrowKind::TwoPhaseBorrow,
            } => {
                let ty = place
                    .ty(&self.body.local_decls, &mut self.ev.cx.interner)
                    .ty;
                if !matches!(
                    self.ev.cx.interner.kind(ty),
                    TyKind::Array(_, Const::Value(0))
                ) {
                    return Err(Unpromotable);
                }
            }
        }
        Ok(())
    }

    fn validate_rvalue(&mut self, rvalue: &Rvalue) -> Result<(), Unpromotable> {
        match rvalue {
            // Promoted values are retagged, so nothing that was not.
            Rvalue::Use(_, WithRetag::No) => Err(Unpromotable),
            Rvalue::Use(operand, WithRetag::Yes) | Rvalue::Repeat(operand, _) => {
                self.validate_operand(operand)
            }
            Rvalue::Discriminant(place) => self.validate_place(place),
            Rvalue::CopyForDeref(place) => self.validate_operand(&Operand::Copy(place.clone())),
            // Constants cannot have addresses as integers.
            Rvalue::Cast(CastKind::PointerExposeProvenance, ..) => Err(Unpromotable),
            Rvalue::Cast(_, operand, _) | Rvalue::UnaryOp(_, operand) => {
                self.validate_operand(operand)
            }
            Rvalue::BinaryOp(op, operands) => {
                let (lhs, rhs) = &**operands;
                self.validate_binary_op(*op, lhs, rhs)?;
                self.validate_operand(lhs)?;
                self.validate_operand(rhs)
            }
            // A raw reborrow: making the pointer is fine, using it is not.
            Rvalue::RawPtr(_, place) => match self.reborrowed(place) {
                Some(base) => self.validate_place(&base),
                None => Err(Unpromotable),
            },
            Rvalue::Ref(kind, place) => {
                // A reborrow is like a copy of the reference.
                let simplified = self.reborrowed(place).unwrap_or_else(|| place.clone());
                self.validate_place(&simplified)?;
                self.validate_ref(*kind, place)
            }
            Rvalue::Aggregate(_, operands) => operands
                .iter()
                .try_for_each(|operand| self.validate_operand(operand)),
        }
    }

    /// The reference `place` dereferences last, if it does.
    fn reborrowed(&mut self, place: &Place) -> Option<Place> {
        let (PlaceElem::Deref, base) = place.projection.split_last()? else {
            return None;
        };
        let base = Place {
            local: place.local,
            projection: base.to_vec(),
        };
        let base_ty = base.ty(&self.body.local_decls, &mut self.ev.cx.interner).ty;
        matches!(self.ev.cx.interner.kind(base_ty), TyKind::Ref(..)).then_some(base)
    }

    /// Whether `lhs op rhs` surely does not fail: an integer division or
    /// remainder only by a known divisor that is not zero (or `-1` with a
    /// known dividend that is not the minimum). Raw and function pointers
    /// are never compared in a constant.
    fn validate_binary_op(
        &mut self,
        op: BinOp,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unpromotable> {
        let interner = &mut self.ev.cx.interner;
        let lhs_ty = lhs.ty(&self.body.local_decls, interner);
        let kind = interner.kind(lhs_ty).clone();
        if let TyKind::RawPtr(..) | TyKind::FnPtr(..) = kind {
            return Err(Unpromotable);
        }
        let (BinOp::Div | BinOp::Rem) = op else {
            return Ok(());
        };
        let signed = match kind {
            TyKind::Int(_) => true,
            TyKind::Uint(_) => false,
            _ => return Ok(()),
        };
        let size = self.ev.scalar_size(lhs_ty);
        let known = |validator: &mut Self, operand: &Operand| match operand {
            Operand::Constant(constant) => validator.eval_scalar(&constant.value),
            _ => None,
        };
        let mask = crate::interpret::size_mask(size);
        let rhs_value = known(self, rhs).map(|bits| bits & mask);
        let Some(rhs_value) = rhs_value.filter(|&bits| bits != 0) else {
            return Err(Unpromotable);
        };
        if signed && rhs_value == mask {
            // The divisor is -1: the dividend must not be the minimum.
            let min = (mask >> 1) + 1;
            match known(self, lhs).map(|bits| bits & mask) {
                Some(lhs_value) if lhs_value != min => {}
                _ => return Err(Unpromotable),
            }
        }
        Ok(())
    }

    /// The blocks every evaluation that finishes goes through: from the
    /// start, while each goes on to one block (a call, drop or assertion
    /// that does not go on fails the evaluation anyway).
    fn is_promotion_safe_block(&mut self, block: BasicBlock) -> bool {
        let body = self.body;
        let safe = self.promotion_safe_blocks.get_or_insert_with(|| {
            let mut safe = FxHashSet::default();
            let mut current = START_BLOCK;
            loop {
                safe.insert(current);
                current = match body.block(current).terminator().kind {
                    TerminatorKind::Goto { target }
                    | TerminatorKind::Call {
                        target: Some(target),
                        ..
                    }
                    | TerminatorKind::Drop { target, .. }
                    | TerminatorKind::Assert { target, .. } => target,
                    _ => break,
                };
            }
            safe
        });
        safe.contains(&block)
    }

    /// Whether a call can be promoted: for compatibility, a `const fn`'s in
    /// a block a constant's or static's evaluation surely runs. (The `std`
    /// functions rustc marks `#[rustc_promotable]`, promoted everywhere, do
    /// not exist in Bluing's yet; see DESIGN.md.)
    fn validate_call(
        &mut self,
        func: &Operand,
        args: &[Spanned<Operand>],
        block: BasicBlock,
    ) -> Result<(), Unpromotable> {
        self.validate_operand(func)?;
        for arg in args {
            self.validate_operand(&arg.node)?;
        }
        if !matches!(
            self.const_kind,
            Some(ConstContext::Static | ConstContext::Const)
        ) {
            return Err(Unpromotable);
        }
        let func_ty = func.ty(&self.body.local_decls, &mut self.ev.cx.interner);
        let is_const_fn = match *self.ev.cx.interner.kind(func_ty) {
            TyKind::FnDef(CallableId::Fn(id), _) => self.ev.cx.hir.functions[id].is_const,
            // Constructors are `const fn`s.
            TyKind::FnDef(CallableId::StructCtor(_) | CallableId::VariantCtor(_), _) => true,
            _ => false,
        };
        if !is_const_fn || !self.is_promotion_safe_block(block) {
            return Err(Unpromotable);
        }
        Ok(())
    }
}
