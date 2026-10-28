//! The trait solver: proving that types implement traits, and normalizing
//! associated types.
//!
//! An obligation `T: Trait<..>` is proved by one of its candidates: a where
//! clause in scope (the param env), an impl, or one of the compiler's
//! built-in impls (`Sized`, and `Copy` and `Clone` for tuples, arrays and
//! function types). Candidates are tried in a snapshot, with their nested
//! obligations evaluated, so that only those that can apply remain; an
//! obligation with exactly one is selected and its candidate applied, which
//! can teach inference about the types involved. As in rustc, an
//! obligation whose `Self` type is still unknown waits.
//!
//! An associated type `<T as Trait>::Item` normalizes to what the impl that
//! proves `T: Trait` says, or to what a where clause `T: Trait<Item = U>`
//! says; with only a where clause `T: Trait`, it stays as it is (rigid).
//! When `T` is not known yet, it becomes an inference variable with an
//! obligation that decides it later.

mod builtin;
mod instance;

pub use instance::FnResolution;
pub mod orphan;
mod project;
mod report;
mod select;

use bluing_base::{FileId, TextRange};
use bluing_hir::GenericOwner;
use bluing_ty::TraitRef;
use bluing_ty::TyCx;
use bluing_ty::generics::{Generics, ParamKind, generics_of};
use bluing_ty::predicates::{Clause, Predicate};
use bluing_ty::ty::{GenericArg, Substs, Ty, TyKind};

use crate::infer::InferCtxt;

/// How deep nested obligations may go before the solver gives up, as
/// rustc's default recursion limit.
const RECURSION_LIMIT: u32 = 128;

/// Something to prove, and where it came from.
#[derive(Clone, Copy, Debug)]
pub struct Obligation {
    pub predicate: Predicate,
    pub file: FileId,
    pub range: TextRange,
    pub depth: u32,
}

/// What trying to prove an obligation found.
enum Selection {
    /// The obligation holds if these nested obligations do.
    Selected(Vec<Predicate>),
    /// More must be known about the types first.
    Ambiguous,
    /// It cannot hold.
    Unsatisfied,
    /// The nested obligations go on forever.
    Overflow,
}

/// The context obligations are proved in.
pub struct Solver<'s, 'a> {
    pub cx: &'s mut TyCx<'a>,
    /// Evaluates the anonymous constants normalizing meets.
    pub consts: &'s mut dyn bluing_ty::ConstEval,
    pub infer: &'s mut InferCtxt,
    /// The where clauses in scope, with what they imply. Their types are
    /// the item's own generic parameters.
    pub param_env: &'s [Predicate],
    /// For printing types in diagnostics.
    pub generics: &'s Generics,
    /// The crate whose code is checked.
    pub crate_id: bluing_hir::CrateId,
    /// Checking whether impls overlap: an obligation that another crate
    /// could make hold may hold.
    pub intercrate: bool,
}

/// The obligations of a body or item still to prove.
#[derive(Default)]
pub struct Fulfillment {
    pending: Vec<Obligation>,
    /// The obligations reported as failing, so the same one (from two
    /// sources, such as an operator and its normalized output) is reported
    /// once.
    reported: Vec<(Predicate, FileId, TextRange)>,
}

impl Fulfillment {
    pub fn register(&mut self, obligation: Obligation) {
        self.pending.push(obligation);
    }

    /// Whether `obligation` failing at `predicate` is new, to report (as
    /// far as types go: lifetimes do not tell failures apart).
    fn first_failure(
        &mut self,
        cx: &mut TyCx<'_>,
        obligation: &Obligation,
        predicate: Predicate,
    ) -> bool {
        let key = (
            predicate.erase_regions(cx),
            obligation.file,
            obligation.range,
        );
        if self.reported.contains(&key) {
            return false;
        }
        self.reported.push(key);
        true
    }

    /// Proves every obligation it can, as long as that makes progress, and
    /// reports those that cannot hold.
    pub fn select_where_possible(&mut self, solver: &mut Solver<'_, '_>) {
        self.process(solver, true);
    }

    /// Proves what it can without reporting anything; whether nothing
    /// failed (what is left may still hold), as rustc's
    /// `try_evaluate_obligations` finding no errors.
    pub fn evaluate_where_possible(&mut self, solver: &mut Solver<'_, '_>) -> bool {
        self.process(solver, false)
    }

    fn process(&mut self, solver: &mut Solver<'_, '_>, report: bool) -> bool {
        let mut ok = true;
        loop {
            let mut progress = false;
            for obligation in std::mem::take(&mut self.pending) {
                let predicate = solver.resolve_predicate(obligation.predicate);
                match solver.select_predicate(predicate, obligation.depth) {
                    Selection::Selected(nested) => {
                        progress = true;
                        for predicate in nested {
                            self.pending.push(Obligation {
                                predicate,
                                depth: obligation.depth + 1,
                                ..obligation
                            });
                        }
                    }
                    Selection::Ambiguous => self.pending.push(obligation),
                    Selection::Unsatisfied => {
                        progress = true;
                        ok = false;
                        if report && self.first_failure(solver.cx, &obligation, predicate) {
                            solver.report_unsatisfied(&obligation, predicate);
                        }
                    }
                    Selection::Overflow => {
                        progress = true;
                        ok = false;
                        if report && self.first_failure(solver.cx, &obligation, predicate) {
                            solver.report_overflow(&obligation, predicate);
                        }
                    }
                }
            }
            if !progress {
                return ok;
            }
        }
    }

    /// The obligations left, with their types resolved as far as known.
    pub fn take_pending(&mut self, solver: &mut Solver<'_, '_>) -> Vec<Obligation> {
        std::mem::take(&mut self.pending)
            .into_iter()
            .map(|obligation| Obligation {
                predicate: solver.resolve_predicate(obligation.predicate),
                ..obligation
            })
            .collect()
    }
}

impl Solver<'_, '_> {
    pub fn resolve_substs(&mut self, substs: Substs) -> Substs {
        let args: Vec<GenericArg> = self.cx.interner.args(substs).to_vec();
        let args = args
            .into_iter()
            .map(|arg| match arg {
                GenericArg::Ty(ty) => GenericArg::Ty(self.infer.resolve(&mut self.cx.interner, ty)),
                GenericArg::Const(value) => GenericArg::Const(self.infer.resolve_const(value)),
                region => region,
            })
            .collect();
        self.cx.interner.substs(args)
    }

    pub fn resolve_predicate(&mut self, predicate: Predicate) -> Predicate {
        match predicate {
            Predicate::Trait(trait_ref) => Predicate::Trait(TraitRef {
                trait_id: trait_ref.trait_id,
                substs: self.resolve_substs(trait_ref.substs),
            }),
            Predicate::Projection(projection) => {
                Predicate::Projection(bluing_ty::predicates::Projection {
                    alias: bluing_ty::ty::AliasTy {
                        item: projection.alias.item,
                        substs: self.resolve_substs(projection.alias.substs),
                    },
                    ty: self.infer.resolve(&mut self.cx.interner, projection.ty),
                })
            }
        }
    }

    /// Tries to prove `predicate`, keeping what it teaches inference only if
    /// it is selected.
    fn select_predicate(&mut self, predicate: Predicate, depth: u32) -> Selection {
        let snapshot = self.infer.snapshot();
        let selection = match predicate {
            Predicate::Trait(trait_ref) => {
                let (trait_ref, mut nested) = self.normalize_trait_ref(trait_ref, depth);
                match self.select(trait_ref, depth) {
                    Selection::Selected(more) => {
                        nested.extend(more);
                        Selection::Selected(nested)
                    }
                    other => other,
                }
            }
            Predicate::Projection(projection) => self.select_projection(projection, depth),
        };
        match selection {
            Selection::Selected(_) => self.infer.commit(snapshot),
            _ => self.infer.rollback_to(snapshot),
        }
        selection
    }
}

/// Fresh arguments for the generic parameters of `owner` (its parents'
/// included): new lifetimes, and new type and constant variables.
pub fn fresh_substs(cx: &mut TyCx<'_>, infer: &mut InferCtxt, owner: GenericOwner) -> Substs {
    let generics = generics_of(cx.hir, owner);
    let args = generics
        .params
        .iter()
        .map(|param| match param.kind {
            ParamKind::Lifetime => GenericArg::Region(infer.new_region()),
            ParamKind::Type { .. } => GenericArg::Ty(infer.new_ty_var(&mut cx.interner)),
            ParamKind::Const { .. } => GenericArg::Const(infer.new_const_var()),
        })
        .collect();
    cx.interner.substs(args)
}

/// The predicates of `owner` (and its parents) with `substs` substituted,
/// lifetimes erased, and where each was written.
pub fn instantiate_predicates(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(Predicate, TextRange)> {
    let clauses = cx.predicates_with_parents(owner);
    instantiate_clauses(cx, clauses, substs, true)
}

/// [`instantiate_predicates`] keeping the lifetimes, as type checking a
/// body does: they may flow into its types (a projection's value).
pub fn instantiate_predicates_with_regions(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(Predicate, TextRange)> {
    let clauses = cx.predicates_with_parents(owner);
    instantiate_clauses(cx, clauses, substs, false)
}

/// The predicates `owner` states itself, without its parent's, with
/// `substs` substituted.
pub fn instantiate_own_predicates(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(Predicate, TextRange)> {
    let clauses = cx.own_predicates(owner);
    instantiate_clauses(cx, clauses, substs, true)
}

/// [`instantiate_own_predicates`] keeping the lifetimes, as type checking
/// a body does.
pub fn instantiate_own_predicates_with_regions(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(Predicate, TextRange)> {
    let clauses = cx.own_predicates(owner);
    instantiate_clauses(cx, clauses, substs, false)
}

fn instantiate_clauses(
    cx: &mut TyCx<'_>,
    clauses: Vec<Clause>,
    substs: Substs,
    erase: bool,
) -> Vec<(Predicate, TextRange)> {
    clauses
        .into_iter()
        .map(|clause| {
            let predicate = clause.predicate.subst(cx, substs);
            let predicate = if erase {
                predicate.erase_regions(cx)
            } else {
                predicate
            };
            (predicate, clause.range)
        })
        .collect()
}

/// The where clauses that hold inside `owner`, with what they imply,
/// lifetimes erased.
pub fn param_env(cx: &mut TyCx<'_>, owner: GenericOwner) -> Vec<Predicate> {
    let identity = cx.identity_substs(owner);
    let predicates = instantiate_predicates(cx, owner, identity)
        .into_iter()
        .map(|(predicate, _)| predicate)
        .collect();
    let elaborated = cx.elaborate(predicates);
    elaborated
        .into_iter()
        .map(|predicate| predicate.erase_regions(cx))
        .collect()
}

/// [`param_env`] keeping the lifetimes (the item's own), as type checking
/// its body does: a projection's value from a where clause keeps them.
pub fn param_env_with_regions(cx: &mut TyCx<'_>, owner: GenericOwner) -> Vec<Predicate> {
    let identity = cx.identity_substs(owner);
    let predicates = instantiate_predicates_with_regions(cx, owner, identity)
        .into_iter()
        .map(|(predicate, _)| predicate)
        .collect();
    cx.elaborate(predicates)
}

/// Whether `ty` is (or contains) the error type or an erroneous constant,
/// which every obligation on it is taken to satisfy.
pub fn references_error(cx: &TyCx<'_>, ty: Ty) -> bool {
    use bluing_ty::ty::{AliasTy, Const, GenericArg};
    let mut found = false;
    crate::infer::visit(&cx.interner, ty, &mut |kind| {
        found |= match kind {
            TyKind::Error | TyKind::Array(_, Const::Error) => true,
            TyKind::Adt(_, substs)
            | TyKind::FnDef(_, substs)
            | TyKind::Alias(AliasTy { substs, .. }) => cx
                .interner
                .args(*substs)
                .iter()
                .any(|arg| matches!(arg, GenericArg::Const(Const::Error))),
            _ => false,
        };
    });
    found
}

/// What a type needs to be well-formed: the bounds of every struct and enum
/// in it hold for their arguments, every associated type's trait is
/// implemented, and array, slice and tuple elements (all but a tuple's
/// last) are sized.
pub fn wf_obligations(cx: &mut TyCx<'_>, ty: Ty) -> Vec<Predicate> {
    let mut adts = Vec::new();
    let mut aliases = Vec::new();
    let mut sized = Vec::new();
    let interner = &cx.interner;
    crate::infer::visit(interner, ty, &mut |kind| match kind {
        TyKind::Adt(adt, substs) => adts.push((*adt, *substs)),
        TyKind::Alias(alias) => aliases.push(*alias),
        TyKind::Array(element, _) | TyKind::Slice(element) => sized.push(*element),
        TyKind::Tuple(list) => {
            if let Some((_, init)) = interner.tys(*list).split_last() {
                sized.extend_from_slice(init);
            }
        }
        _ => {}
    });
    let mut obligations = Vec::new();
    for (adt, substs) in adts {
        let owner = match adt {
            bluing_ty::ty::AdtId::Struct(id) => GenericOwner::Struct(id),
            bluing_ty::ty::AdtId::Enum(id) => GenericOwner::Enum(id),
        };
        obligations.extend(
            instantiate_predicates(cx, owner, substs)
                .into_iter()
                .map(|(predicate, _)| predicate),
        );
    }
    for alias in aliases {
        obligations.push(Predicate::Trait(cx.alias_trait_ref(alias)));
    }
    if let Some(trait_id) = cx.lang_trait("sized") {
        for element in sized {
            let substs = cx.interner.substs(vec![GenericArg::Ty(element)]);
            obligations.push(Predicate::Trait(TraitRef { trait_id, substs }));
        }
    }
    obligations
}

/// `ty: lang` for a lang item trait, if the standard library defines it.
pub fn lang_predicate(cx: &mut TyCx<'_>, ty: Ty, lang: &str) -> Option<Predicate> {
    let trait_id = cx.lang_trait(lang)?;
    let substs = cx.interner.substs(vec![GenericArg::Ty(ty)]);
    Some(Predicate::Trait(TraitRef { trait_id, substs }))
}
