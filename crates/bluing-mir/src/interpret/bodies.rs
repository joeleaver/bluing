//! The MIR the interpreter runs: each body promoted when it is first
//! needed (const checked first, if it is a constant context's), as
//! rustc's queries promote a body when anything needs it: evaluating it,
//! or promoting another body, which may evaluate a constant that calls
//! it.

use std::rc::Rc;

use bluing_base::{Code, Diagnostic};
use bluing_hir::body::BodyOwner;

use super::Evaluator;
use super::error::{EvalError, EvalResult};
use bluing_typeck::BodyEnv;

use crate::NoMir;
use crate::check_consts::{const_context, owner_loc, owner_name};
use crate::mir::Body;
use crate::transform::{self, PromotedMir};

/// How far promoting a body got.
pub(super) enum Promotion {
    InProgress,
    Done(Rc<PromotedMir>),
}

/// Why a body's MIR is not there to run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MirUnavailable {
    /// The body is another crate's.
    Missing,
    /// Promoting the body needs the body itself, or type checking it found
    /// errors (both reported).
    Erroneous,
}

impl Evaluator<'_, '_> {
    /// `owner`'s MIR after promotion, promoted once.
    pub fn mir_promoted(&mut self, owner: BodyOwner) -> Result<Rc<PromotedMir>, MirUnavailable> {
        match self.q.eval.mir.get(&owner) {
            Some(Promotion::Done(mir)) => return Ok(mir.clone()),
            Some(Promotion::InProgress) => {
                let (file, range) = owner_loc(self.cx, owner);
                let name = owner_name(self.cx, owner);
                self.q.diagnostics.push(Diagnostic::new(
                    file,
                    range,
                    Code::Cycle,
                    format!("cycle detected when promoting constants in MIR for `{name}`"),
                ));
                return Err(MirUnavailable::Erroneous);
            }
            None => {}
        }
        let body = match self.q.mir_built(self.cx, owner) {
            Ok(body) => body,
            Err(NoMir::OtherCrate) => return Err(MirUnavailable::Missing),
            Err(NoMir::Erroneous) => return Err(MirUnavailable::Erroneous),
        };
        self.q.eval.mir.insert(owner, Promotion::InProgress);
        if const_context(self.cx.hir, owner).is_some() {
            self.q.body_qualifs(self.cx, owner);
        }
        let mir = Rc::new(transform::mir_promoted(self, (*body).clone()));
        self.q.eval.mir.insert(owner, Promotion::Done(mir.clone()));
        Ok(mir)
    }

    /// `owner`'s MIR to run; `missing` says what is not supported yet if
    /// it is another crate's. A body const checking found errors in fails
    /// without more errors, as rustc's tainted bodies.
    pub(super) fn evaluable_mir(
        &mut self,
        owner: BodyOwner,
        missing: impl FnOnce(&Self) -> String,
    ) -> EvalResult<Rc<PromotedMir>> {
        // Other crates' bodies stay not supported yet in constants, also
        // once code generation builds them.
        if !self.q.is_checked(self.cx, owner) {
            return Err(EvalError::NotYetSupported(missing(self)));
        }
        match self.mir_promoted(owner) {
            Ok(_) if self.q.qualifs.tainted.contains(&owner) => Err(EvalError::ErroneousConstant),
            // rustc evaluates a body only once borrow checking accepted it.
            Ok(_) if self.mir_borrowck(owner) => Err(EvalError::ErroneousConstant),
            Ok(mir) => Ok(mir),
            Err(MirUnavailable::Missing) => Err(EvalError::NotYetSupported(missing(self))),
            Err(MirUnavailable::Erroneous) => Err(EvalError::ErroneousConstant),
        }
    }

    /// `owner`'s runtime MIR, and its promoted constants', lowered once
    /// (rustc's `optimized_mir` without optimizations, and `promoted_mir`).
    pub fn runtime_mir(&mut self, owner: BodyOwner) -> Result<Rc<PromotedMir>, MirUnavailable> {
        if let Some(mir) = self.q.eval.runtime.get(&owner) {
            return Ok(mir.clone());
        }
        let mir = self.mir_promoted(owner)?;
        let lower = |ev: &mut Self, body: &Body| {
            let mut body = body.clone();
            let mut env = BodyEnv::new(ev.cx, owner);
            transform::runtime_mir(ev.cx, ev.q, &mut env, &mut body);
            Rc::new(body)
        };
        let body = lower(self, &mir.body);
        let promoted = mir.promoted.iter().map(|body| lower(self, body)).collect();
        let runtime = Rc::new(PromotedMir { body, promoted });
        self.q.eval.runtime.insert(owner, runtime.clone());
        Ok(runtime)
    }

    /// Every body's runtime MIR (of those lowered).
    pub fn all_runtime_mir(&self) -> impl Iterator<Item = (BodyOwner, Rc<PromotedMir>)> + '_ {
        (self.q.eval.runtime.iter()).map(|(&owner, mir)| (owner, mir.clone()))
    }

    /// Promotes every body (with MIR), as rustc promotes each before
    /// borrow checking it.
    pub fn promote_all(&mut self) {
        let bodies = self.cx.bodies;
        for &owner in bodies.keys() {
            let _ = self.mir_promoted(owner);
        }
    }

    /// Borrow checks `owner`'s body after promotion, once (rustc's
    /// `mir_borrowck`); whether that found errors, which taint the body.
    /// Other crates' bodies are trusted.
    pub fn mir_borrowck(&mut self, owner: BodyOwner) -> bool {
        if let Some(&tainted) = self.q.eval.borrowck.get(&owner) {
            return tainted;
        }
        let Ok(mir) = self.mir_promoted(owner) else {
            return false;
        };
        let file = owner_loc(self.cx, owner).0;
        let env = BodyEnv::new(self.cx, owner);
        let errors = crate::borrowck::mir_borrowck(self.cx, &env, file, &mir);
        let tainted = errors.iter().any(Diagnostic::is_error);
        self.q.diagnostics.extend(errors);
        self.q.eval.borrowck.insert(owner, tainted);
        tainted
    }

    /// Borrow checks every body promoted (rustc's analysis checks every
    /// body owner).
    pub fn borrowck_all(&mut self) {
        let mut owners: Vec<BodyOwner> = self.promoted_mir().map(|(owner, _)| owner).collect();
        owners.sort();
        for owner in owners {
            self.mir_borrowck(owner);
        }
    }

    /// Every body's MIR after promotion (of those promoted).
    pub fn promoted_mir(&self) -> impl Iterator<Item = (BodyOwner, Rc<PromotedMir>)> + '_ {
        self.q
            .eval
            .mir
            .iter()
            .filter_map(|(&owner, state)| match state {
                Promotion::Done(mir) => Some((owner, mir.clone())),
                Promotion::InProgress => None,
            })
    }
}
