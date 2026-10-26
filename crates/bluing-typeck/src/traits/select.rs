//! Selecting the candidate that proves an obligation.

use bluing_hir::{GenericOwner, ImplId};
use bluing_ty::TraitRef;
use bluing_ty::fold::{EraseRegions, fold_substs, subst_substs};
use bluing_ty::ty::{GenericArg, InferTy, TyKind};

use super::{RECURSION_LIMIT, Selection, Solver, fresh_substs, instantiate_predicates};

/// A way an obligation could be proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Candidate {
    /// A where clause in scope.
    Param(TraitRef),
    Impl(ImplId),
    /// One of the compiler's built-in impls.
    Builtin,
}

/// What evaluating an obligation in a snapshot found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Eval {
    Holds,
    Ambiguous,
    Fails,
    Overflow,
}

impl Eval {
    /// Both must hold.
    fn and(self, other: Eval) -> Eval {
        use Eval::*;
        match (self, other) {
            (Overflow, _) | (_, Overflow) => Overflow,
            (Fails, _) | (_, Fails) => Fails,
            (Ambiguous, _) | (_, Ambiguous) => Ambiguous,
            (Holds, Holds) => Holds,
        }
    }
}

impl Solver<'_, '_> {
    /// Tries to prove `trait_ref`. When one candidate remains, it is
    /// applied: inference learns what it implies, and its nested
    /// obligations are returned.
    pub(super) fn select(&mut self, trait_ref: TraitRef, depth: u32) -> Selection {
        if depth > RECURSION_LIMIT {
            return Selection::Overflow;
        }
        let args: Vec<GenericArg> = self.cx.interner.args(trait_ref.substs).to_vec();
        if args.iter().any(|arg| match arg {
            GenericArg::Ty(ty) => super::references_error(self.cx, *ty),
            _ => false,
        }) {
            return Selection::Selected(Vec::new());
        }
        let self_ty = self.cx.trait_self_ty(trait_ref);
        let self_ty = self.infer.shallow_resolve(&mut self.cx.interner, self_ty);
        match self.cx.interner.kind(self_ty) {
            TyKind::Infer(InferTy::Ty(_)) => return Selection::Ambiguous,
            // Every integer and float type is `Sized`, `Copy` and `Clone`.
            TyKind::Infer(InferTy::Int(_) | InferTy::Float(_))
                if self.is_builtin_trait(trait_ref) =>
            {
                return Selection::Selected(Vec::new());
            }
            _ => {}
        }
        let mut viable = Vec::new();
        for candidate in self.assemble(trait_ref) {
            match self.evaluate_candidate(candidate, trait_ref, depth) {
                Eval::Holds | Eval::Ambiguous => viable.push(candidate),
                Eval::Fails => {}
                Eval::Overflow => return Selection::Overflow,
            }
        }
        // A where clause wins over impls, as in rustc.
        if viable.len() > 1 {
            let params: Vec<Candidate> = viable
                .iter()
                .copied()
                .filter(|candidate| matches!(candidate, Candidate::Param(_)))
                .collect();
            if params.len() == 1 {
                viable = params;
            }
        }
        match viable.as_slice() {
            [] => Selection::Unsatisfied,
            [candidate] => match self.confirm(*candidate, trait_ref) {
                Some(nested) => Selection::Selected(nested),
                None => Selection::Unsatisfied,
            },
            _ => Selection::Ambiguous,
        }
    }

    /// Whether `trait_ref` could hold, changing nothing.
    fn evaluate(&mut self, trait_ref: TraitRef, depth: u32) -> Eval {
        let snapshot = self.infer.snapshot();
        let eval = match self.select(trait_ref, depth) {
            Selection::Selected(nested) => nested.into_iter().fold(Eval::Holds, |eval, nested| {
                eval.and(self.evaluate(nested, depth + 1))
            }),
            Selection::Ambiguous => Eval::Ambiguous,
            Selection::Unsatisfied => Eval::Fails,
            Selection::Overflow => Eval::Overflow,
        };
        self.infer.rollback_to(snapshot);
        eval
    }

    fn evaluate_candidate(
        &mut self,
        candidate: Candidate,
        trait_ref: TraitRef,
        depth: u32,
    ) -> Eval {
        let snapshot = self.infer.snapshot();
        let eval = match self.confirm(candidate, trait_ref) {
            Some(nested) => nested.into_iter().fold(Eval::Holds, |eval, nested| {
                eval.and(self.evaluate(nested, depth + 1))
            }),
            None => Eval::Fails,
        };
        self.infer.rollback_to(snapshot);
        eval
    }

    fn assemble(&mut self, trait_ref: TraitRef) -> Vec<Candidate> {
        let mut candidates: Vec<Candidate> = self
            .param_env
            .iter()
            .filter(|env| env.trait_id == trait_ref.trait_id)
            .map(|&env| Candidate::Param(env))
            .collect();
        candidates.extend(
            self.cx
                .impl_trait_refs
                .iter()
                .filter(|(_, impl_ref)| impl_ref.trait_id == trait_ref.trait_id)
                .map(|(id, _)| Candidate::Impl(id)),
        );
        if self.builtin_nested(trait_ref).is_some() {
            candidates.push(Candidate::Builtin);
        }
        candidates
    }

    /// Applies a candidate: unifies what it proves with `trait_ref` and
    /// returns its nested obligations, or `None` if it does not apply.
    fn confirm(&mut self, candidate: Candidate, trait_ref: TraitRef) -> Option<Vec<TraitRef>> {
        match candidate {
            Candidate::Param(env) => {
                self.infer
                    .unify_args(&mut self.cx.interner, env.substs, trait_ref.substs)
                    .ok()?;
                Some(Vec::new())
            }
            Candidate::Impl(id) => {
                let owner = GenericOwner::Impl(id);
                let substs = fresh_substs(self.cx, self.infer, owner);
                let impl_ref = self.cx.impl_trait_refs[id];
                let impl_substs = subst_substs(&mut self.cx.interner, impl_ref.substs, substs);
                let impl_substs =
                    fold_substs(&mut EraseRegions(&mut self.cx.interner), impl_substs);
                self.infer
                    .unify_args(&mut self.cx.interner, impl_substs, trait_ref.substs)
                    .ok()?;
                let nested = instantiate_predicates(self.cx, owner, substs);
                Some(nested.into_iter().map(|(nested, _)| nested).collect())
            }
            Candidate::Builtin => self.builtin_nested(trait_ref),
        }
    }
}
