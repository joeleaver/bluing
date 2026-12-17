//! Exhaustiveness analysis of THIR patterns, as rustc's
//! `rustc_pattern_analysis`: patterns are taken apart into constructors
//! and fields ([`lower`]), and the usefulness algorithm finds the values no
//! pattern matches ([`usefulness`]), printed as witnesses ([`witness`]).
//! `check_match` (in [`crate::thir`]) decides what to check and reports.

mod ctor;
mod inhabited;
mod lower;
mod usefulness;
mod witness;

use bluing_ty::ty::{Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::BodyEnv;

pub use usefulness::{DeconPat, Place};

/// What the analysis of a body's patterns needs: the types, with the
/// body's where clauses and module (which decides what is visibly empty).
pub struct PatCx<'a, 'cx> {
    pub cx: &'a mut TyCx<'cx>,
    pub consts: &'a mut dyn ConstEval,
    pub env: &'a mut BodyEnv,
}

impl PatCx<'_, '_> {
    fn kind(&self, ty: Ty) -> TyKind {
        self.cx.interner.kind(ty).clone()
    }

    pub fn display(&self, ty: Ty) -> String {
        self.cx.display(ty, Some(self.env.generics()))
    }
}
