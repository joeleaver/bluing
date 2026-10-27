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
use crate::check_consts::{const_context, owner_loc, owner_name};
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
    /// Promoting the body needs the body itself (reported).
    Cycle,
}

impl Evaluator<'_, '_> {
    /// `owner`'s MIR after promotion, promoted once.
    pub fn mir_promoted(&mut self, owner: BodyOwner) -> Result<Rc<PromotedMir>, MirUnavailable> {
        match self.mir.get(&owner) {
            Some(Promotion::Done(mir)) => return Ok(mir.clone()),
            Some(Promotion::InProgress) => {
                let (file, range) = owner_loc(self.cx, owner);
                let name = owner_name(self.cx, owner);
                self.diagnostics.push(Diagnostic::new(
                    file,
                    range,
                    Code::Cycle,
                    format!("cycle detected when promoting constants in MIR for `{name}`"),
                ));
                return Err(MirUnavailable::Cycle);
            }
            None => {}
        }
        let built = self.built;
        let Some(body) = built.get(&owner) else {
            return Err(MirUnavailable::Missing);
        };
        self.mir.insert(owner, Promotion::InProgress);
        if const_context(self.cx.hir, owner).is_some() {
            self.qualifs.body_qualifs(self.cx, owner);
        }
        let mir = Rc::new(transform::mir_promoted(self, body.clone()));
        // What const checking found, of this body and of the constants
        // promotion asked about.
        self.diagnostics.append(&mut self.qualifs.diagnostics);
        self.mir.insert(owner, Promotion::Done(mir.clone()));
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
        match self.mir_promoted(owner) {
            Ok(_) if self.qualifs.tainted.contains(&owner) => Err(EvalError::ErroneousConstant),
            Ok(mir) => Ok(mir),
            Err(MirUnavailable::Missing) => Err(EvalError::NotYetSupported(missing(self))),
            Err(MirUnavailable::Cycle) => Err(EvalError::ErroneousConstant),
        }
    }

    /// Promotes every body, as rustc promotes each before borrow checking
    /// it.
    pub fn promote_all(&mut self) {
        let built = self.built;
        for &owner in built.keys() {
            let _ = self.mir_promoted(owner);
        }
    }

    /// Every body's MIR after promotion (of those promoted).
    pub fn promoted_mir(&self) -> impl Iterator<Item = (BodyOwner, Rc<PromotedMir>)> + '_ {
        self.mir.iter().filter_map(|(&owner, state)| match state {
            Promotion::Done(mir) => Some((owner, mir.clone())),
            Promotion::InProgress => None,
        })
    }
}
