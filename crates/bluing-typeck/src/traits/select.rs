//! Selecting the candidate that proves an obligation.

use bluing_hir::{GenericOwner, ImplId};
use bluing_ty::TraitRef;
use bluing_ty::fold::{EraseRegions, fold_substs, subst_substs};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{GenericArg, InferTy, TyKind};

use super::{
    RECURSION_LIMIT, Selection, Solver, fresh_substs, instantiate_predicates_with_regions,
};

/// A way an obligation could be proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Candidate {
    /// A where clause in scope.
    Param(TraitRef),
    Impl(ImplId),
    /// One of the compiler's built-in impls.
    Builtin,
}

/// Which candidate proves an obligation, as far as can be told now.
pub(super) enum Pick {
    One(Candidate),
    Ambiguous,
    None,
    Overflow,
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
        if self.intercrate && !self.is_knowable(trait_ref) {
            return Selection::Ambiguous;
        }
        match self.pick(trait_ref, depth) {
            Pick::One(candidate) => match self.confirm(candidate, trait_ref) {
                Some(nested) => Selection::Selected(nested),
                None => Selection::Unsatisfied,
            },
            Pick::Ambiguous => Selection::Ambiguous,
            Pick::None => Selection::Unsatisfied,
            Pick::Overflow => Selection::Overflow,
        }
    }

    /// The one candidate that can prove `trait_ref`, if there is one.
    pub(super) fn pick(&mut self, trait_ref: TraitRef, depth: u32) -> Pick {
        let mut viable = Vec::new();
        for candidate in self.assemble(trait_ref) {
            match self.evaluate_candidate(candidate, trait_ref, depth) {
                Eval::Holds | Eval::Ambiguous => viable.push(candidate),
                Eval::Fails => {}
                Eval::Overflow => return Pick::Overflow,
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
            [] => Pick::None,
            [candidate] => Pick::One(*candidate),
            _ => Pick::Ambiguous,
        }
    }

    /// Whether `predicate` could hold (it holds, or may once more is known),
    /// changing nothing.
    pub fn may_hold(&mut self, predicate: Predicate) -> bool {
        !matches!(self.evaluate(predicate, 0), Eval::Fails)
    }

    /// Whether `predicate` holds with what is known now, changing nothing.
    pub fn holds(&mut self, predicate: Predicate) -> bool {
        matches!(self.evaluate(predicate, 0), Eval::Holds)
    }

    /// Whether `predicate` holds, as [`Solver::holds`]; `None` when it does
    /// not only because the standard library does not implement its traits
    /// for `str`, slices and function pointers yet (milestone 6), so
    /// whether it holds in Rust is not known.
    pub fn holds_unless_std_pending(&mut self, predicate: Predicate) -> Option<bool> {
        self.evaluate_unless_std_pending(predicate, 0)
    }

    fn evaluate_unless_std_pending(&mut self, predicate: Predicate, depth: u32) -> Option<bool> {
        let snapshot = self.infer.snapshot();
        let predicate = self.resolve_predicate(predicate);
        let holds = match self.select_predicate(predicate, depth) {
            Selection::Selected(nested) => {
                let mut holds = Some(true);
                for nested in nested {
                    match self.evaluate_unless_std_pending(nested, depth + 1) {
                        Some(true) => {}
                        Some(false) => {
                            holds = Some(false);
                            break;
                        }
                        None => holds = None,
                    }
                }
                holds
            }
            Selection::Unsatisfied => match predicate {
                Predicate::Trait(trait_ref) if self.std_impls_pending(trait_ref) => None,
                _ => Some(false),
            },
            Selection::Ambiguous | Selection::Overflow => Some(false),
        };
        self.infer.rollback_to(snapshot);
        holds
    }

    /// Whether `predicate` could hold, changing nothing.
    fn evaluate(&mut self, predicate: Predicate, depth: u32) -> Eval {
        let snapshot = self.infer.snapshot();
        let eval = match self.select_predicate(predicate, depth) {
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
            .filter_map(|predicate| match predicate {
                Predicate::Trait(env) if env.trait_id == trait_ref.trait_id => {
                    Some(Candidate::Param(*env))
                }
                _ => None,
            })
            .collect();
        // Impls of `Sized` are errors; only the built-in rules decide it.
        if Some(trait_ref.trait_id) != self.cx.lang_trait("sized") {
            let substs = self.resolve_substs(trait_ref.substs);
            let impls = self
                .cx
                .trait_impls
                .get(&trait_ref.trait_id)
                .cloned()
                .unwrap_or_default();
            candidates.extend(
                impls
                    .into_iter()
                    .filter(|&id| {
                        self.cx
                            .args_may_unify(self.cx.impl_trait_refs[id].substs, substs)
                    })
                    .map(Candidate::Impl),
            );
        }
        if self.builtin_nested(trait_ref).is_some() {
            candidates.push(Candidate::Builtin);
        }
        candidates
    }

    /// Applies a candidate: unifies what it proves with `trait_ref` and
    /// returns its nested obligations, or `None` if it does not apply.
    pub(super) fn confirm(
        &mut self,
        candidate: Candidate,
        trait_ref: TraitRef,
    ) -> Option<Vec<Predicate>> {
        match candidate {
            Candidate::Param(env) => {
                self.infer
                    .unify_args(&mut self.cx.interner, env.substs, trait_ref.substs)
                    .ok()?;
                Some(Vec::new())
            }
            Candidate::Impl(id) => self.confirm_impl(id, trait_ref).map(|(_, nested)| nested),
            Candidate::Builtin => self.builtin_nested(trait_ref),
        }
    }

    /// Applies an impl to `trait_ref`: its arguments and nested obligations.
    pub(super) fn confirm_impl(
        &mut self,
        id: ImplId,
        trait_ref: TraitRef,
    ) -> Option<(bluing_ty::ty::Substs, Vec<Predicate>)> {
        let owner = GenericOwner::Impl(id);
        let substs = fresh_substs(self.cx, self.infer, owner);
        let impl_ref = self.cx.impl_trait_refs[id];
        let impl_substs = subst_substs(&mut self.cx.interner, impl_ref.substs, substs);
        let impl_substs = fold_substs(&mut EraseRegions::new(&mut self.cx.interner), impl_substs);
        self.infer
            .unify_args(&mut self.cx.interner, impl_substs, trait_ref.substs)
            .ok()?;
        let nested = instantiate_predicates_with_regions(self.cx, owner, substs);
        Some((
            substs,
            nested.into_iter().map(|(nested, _)| nested).collect(),
        ))
    }
}
