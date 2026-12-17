//! Speculative inference, as rustc's `fudge_inference_if_ok`: what a
//! computation finds is kept, but inference itself is rolled back, and the
//! variables the computation made become fresh ones, unrelated to
//! anything.

use rustc_hash::FxHashMap;

use bluing_ty::fold::{TyFolder, super_fold_ty};
use bluing_ty::ty::{Const, InferTy, Interner, Ty, TyKind, TypeFlags};

use super::InferCtxt;

/// How many variables of each kind existed: those after are the
/// computation's.
#[derive(Clone, Copy)]
pub struct VarCounts {
    tys: u32,
    ints: u32,
    floats: u32,
    consts: u32,
}

impl InferCtxt {
    pub fn var_counts(&self) -> VarCounts {
        VarCounts {
            tys: self.tys.len() as u32,
            ints: self.ints.len() as u32,
            floats: self.floats.len() as u32,
            consts: self.consts.len() as u32,
        }
    }

    /// `ty` (resolved before rolling back) with each variable made since
    /// `counts` replaced by a fresh one, the same for the same variable.
    pub fn fudge(&mut self, interner: &mut Interner, counts: VarCounts, ty: Ty) -> Ty {
        Fudger {
            infer: self,
            interner,
            counts,
            replaced: FxHashMap::default(),
            consts: FxHashMap::default(),
        }
        .fold_ty(ty)
    }
}

struct Fudger<'a> {
    infer: &'a mut InferCtxt,
    interner: &'a mut Interner,
    counts: VarCounts,
    replaced: FxHashMap<InferTy, Ty>,
    consts: FxHashMap<u32, Const>,
}

impl TyFolder for Fudger<'_> {
    fn interner(&mut self) -> &mut Interner {
        self.interner
    }

    fn fold_ty(&mut self, ty: Ty) -> Ty {
        if !self.interner.flags(ty).intersects(TypeFlags::HAS_INFER) {
            return ty;
        }
        let TyKind::Infer(var) = *self.interner.kind(ty) else {
            return super_fold_ty(self, ty);
        };
        let made_since = match var {
            InferTy::Ty(index) => index >= self.counts.tys,
            InferTy::Int(index) => index >= self.counts.ints,
            InferTy::Float(index) => index >= self.counts.floats,
        };
        if !made_since {
            return ty;
        }
        if let Some(&fresh) = self.replaced.get(&var) {
            return fresh;
        }
        let fresh = match var {
            InferTy::Ty(_) => self.infer.new_ty_var(self.interner),
            InferTy::Int(_) => self.infer.new_int_var(self.interner),
            InferTy::Float(_) => self.infer.new_float_var(self.interner),
        };
        self.replaced.insert(var, fresh);
        fresh
    }

    fn fold_const(&mut self, value: Const) -> Const {
        match value {
            Const::Infer(index) if index >= self.counts.consts => *self
                .consts
                .entry(index)
                .or_insert_with(|| self.infer.new_const_var()),
            other => other,
        }
    }
}
