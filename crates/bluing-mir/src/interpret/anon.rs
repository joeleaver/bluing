//! Evaluating the anonymous constants in types for type checking (rustc's
//! `const_eval_resolve_for_typeck`): a value of an integer, `bool` or
//! `char` type, whose bits are the constant in the type.

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic};
use bluing_hir::AnonConstId;
use bluing_hir::body::{AnonConstKind, BodyOwner};
use bluing_ty::ty::{Const, TyKind};
use bluing_typeck::BodyEnv;

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::{Evaluator, Failure, State, has_params, ty_has_params};
use crate::check_consts::{owner_loc, owner_name};
use crate::mir::visit::Visitor;
use crate::mir::{BasicBlock, Constant, ConstantValue, Location};

/// Finds the generic parameters a body's constants mention.
struct MentionsParams<'a, 'cx> {
    cx: &'a bluing_ty::TyCx<'cx>,
    found: bool,
}

impl Visitor for MentionsParams<'_, '_> {
    fn visit_constant(&mut self, constant: &Constant, _: Location) {
        self.found |= ty_has_params(self.cx, constant.ty);
        if let ConstantValue::Unevaluated { substs, .. } | ConstantValue::Promoted { substs, .. } =
            constant.value
        {
            self.found |= has_params(self.cx, substs);
        }
    }
}

impl Evaluator<'_, '_> {
    /// The value of anonymous constant `id`, evaluated once: its bits,
    /// [`Const::Error`] if evaluating it failed (reported), or the constant
    /// itself while its value depends on generic parameters (a repeat
    /// count's may use its function's).
    pub fn eval_anon_const(&mut self, id: AnonConstId) -> Const {
        let owner = BodyOwner::AnonConst(id);
        match self.q.eval.anon_consts.get(&id) {
            Some(State::Done(Some(value))) => return self.value_bits(value.alloc),
            Some(State::Done(None)) => return Const::Error,
            Some(State::InProgress) => {
                let (file, range) = owner_loc(self.cx, owner);
                // What rustc's query is called: a discriminant is
                // evaluated as any constant, the others for the type system.
                let message = match self.cx.anon_consts[id].kind {
                    AnonConstKind::Discriminant => format!(
                        "cycle detected when simplifying constant for the type system `{}`",
                        owner_name(self.cx, owner)
                    ),
                    AnonConstKind::ConstArg | AnonConstKind::RepeatCount => {
                        "cycle detected when evaluating type-level constant".to_owned()
                    }
                };
                let cycle = Diagnostic::new(file, range, Code::Cycle, message);
                if !self.q.diagnostics.contains(&cycle) {
                    self.q.diagnostics.push(cycle);
                }
                return Const::Error;
            }
            None => {}
        }
        let ty = match self.cx.anon_const_tys.get(&id) {
            Some(&ty) if !matches!(self.cx.interner.kind(ty), TyKind::Error) => ty,
            // Its type is unknown: lowering what it is in failed, which was
            // reported.
            _ => return Const::Error,
        };
        // A repeat count is evaluated with its function's parameters as
        // they are, and its value may not depend on them.
        let substs = BodyEnv::new(self.cx, owner).identity_substs(self.cx);
        self.q.eval.anon_consts.insert(id, State::InProgress);
        let result = Interp::evaluate_const_body(self, owner, ty, substs);
        if let Err(Failure {
            error: EvalError::TooGeneric,
            ..
        }) = result
        {
            self.q.eval.anon_consts.remove(&id);
            return Const::Unevaluated(id);
        }
        let value = self.finish(owner, result);
        self.q.eval.anon_consts.insert(id, State::Done(value));
        if value.is_some() && has_params(self.cx, substs) {
            self.lint_unchecked(id);
        }
        match value {
            Some(value) => self.value_bits(value.alloc),
            None => Const::Error,
        }
    }

    /// The bits of anonymous constant `id`, an enum discriminant a body
    /// names (rustc's `Const::Unevaluated` of one): its literal's, or what
    /// evaluating it gives.
    pub fn eval_anon_bits(&mut self, id: AnonConstId) -> EvalResult<u128> {
        match self.cx.anon_const_value(self.q, id) {
            Const::Value(bits) => Ok(bits),
            Const::Unevaluated(_) => Err(EvalError::TooGeneric),
            // Reported where it failed.
            Const::Error | Const::Param(_) | Const::Infer(_) => Err(EvalError::ErroneousConstant),
        }
    }

    /// rustc's `const_evaluatable_unchecked`: a repeat count evaluated with
    /// its function's parameters, whose MIR mentions them (rustc's
    /// `is_polymorphic`), though its value turned out not to depend on
    /// them. (A trivial constant, which rustc leaves out, mentions none.)
    fn lint_unchecked(&mut self, id: AnonConstId) {
        let owner = BodyOwner::AnonConst(id);
        // As built, before promotion, as rustc computes it.
        let Ok(body) = self.q.mir_built(self.cx, owner) else {
            return;
        };
        let mut finder = MentionsParams {
            cx: self.cx,
            found: false,
        };
        for decl in &body.local_decls {
            finder.found |= ty_has_params(self.cx, decl.ty);
        }
        for (index, block) in body.basic_blocks.iter().enumerate() {
            finder.visit_basic_block(BasicBlock(index as u32), block);
        }
        if finder.found {
            let (file, range) = owner_loc(self.cx, owner);
            let message = "cannot use constants which depend on generic parameters in types";
            let lint = Diagnostic::lint(file, range, Lint::ConstEvaluatableUnchecked, message);
            self.q.diagnostics.push(lint);
        }
    }

    /// The bits of the scalar in global memory `alloc`.
    fn value_bits(&self, alloc: super::AllocId) -> Const {
        let bits = self.q.eval.globals.read_scalar_bits(alloc);
        Const::Value(bits.expect("a constant in a type is a scalar"))
    }
}
