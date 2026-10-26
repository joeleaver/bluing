//! The trait solver: proving that types implement traits.
//!
//! An obligation `T: Trait<..>` is proved by one of its candidates: a where
//! clause in scope (the param env), an impl, or one of the compiler's
//! built-in impls (`Sized`, and `Copy` and `Clone` for tuples, arrays and
//! function types). Candidates are tried in a snapshot, with their nested
//! obligations evaluated, so that only those that can apply remain; an
//! obligation with exactly one is selected and its candidate applied, which
//! can teach inference about the types involved. As in rustc, an
//! obligation whose `Self` type is still unknown waits.

mod builtin;
mod select;

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::GenericOwner;
use bluing_ty::TraitRef;
use bluing_ty::TyCx;
use bluing_ty::fold::{EraseRegions, fold_substs};
use bluing_ty::generics::{Generics, ParamKind, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{GenericArg, Region, Substs, Ty, TyKind};

use crate::infer::InferCtxt;

/// How deep nested obligations may go before the solver gives up, as
/// rustc's default recursion limit.
const RECURSION_LIMIT: u32 = 128;

/// Something to prove, and where it came from.
#[derive(Clone, Copy, Debug)]
pub struct Obligation {
    pub trait_ref: TraitRef,
    pub file: FileId,
    pub range: TextRange,
    pub depth: u32,
}

/// What trying to prove an obligation found.
enum Selection {
    /// The obligation holds if these nested obligations do.
    Selected(Vec<TraitRef>),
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
    pub infer: &'s mut InferCtxt,
    /// The where clauses in scope, with the supertraits they imply. Their
    /// types are the item's own generic parameters.
    pub param_env: &'s [TraitRef],
    /// For printing types in diagnostics.
    pub generics: &'s Generics,
}

/// The obligations of a body or item still to prove.
#[derive(Default)]
pub struct Fulfillment {
    pending: Vec<Obligation>,
}

impl Fulfillment {
    pub fn register(&mut self, obligation: Obligation) {
        self.pending.push(obligation);
    }

    /// Proves every obligation it can, as long as that makes progress, and
    /// reports those that cannot hold.
    pub fn select_where_possible(&mut self, solver: &mut Solver<'_, '_>) {
        loop {
            let mut progress = false;
            for obligation in std::mem::take(&mut self.pending) {
                let trait_ref = solver.resolve_trait_ref(obligation.trait_ref);
                match solver.select(trait_ref, obligation.depth) {
                    Selection::Selected(nested) => {
                        progress = true;
                        for trait_ref in nested {
                            self.pending.push(Obligation {
                                trait_ref,
                                depth: obligation.depth + 1,
                                ..obligation
                            });
                        }
                    }
                    Selection::Ambiguous => self.pending.push(obligation),
                    Selection::Unsatisfied => {
                        progress = true;
                        solver.report_unsatisfied(&obligation, trait_ref);
                    }
                    Selection::Overflow => {
                        progress = true;
                        solver.report_overflow(&obligation, trait_ref);
                    }
                }
            }
            if !progress {
                return;
            }
        }
    }

    /// The obligations left, with their types resolved as far as known.
    pub fn take_pending(&mut self, solver: &mut Solver<'_, '_>) -> Vec<Obligation> {
        std::mem::take(&mut self.pending)
            .into_iter()
            .map(|obligation| Obligation {
                trait_ref: solver.resolve_trait_ref(obligation.trait_ref),
                ..obligation
            })
            .collect()
    }
}

impl Solver<'_, '_> {
    pub fn resolve_trait_ref(&mut self, trait_ref: TraitRef) -> TraitRef {
        let args: Vec<GenericArg> = self.cx.interner.args(trait_ref.substs).to_vec();
        let args = args
            .into_iter()
            .map(|arg| match arg {
                GenericArg::Ty(ty) => GenericArg::Ty(self.infer.resolve(&mut self.cx.interner, ty)),
                GenericArg::Const(value) => GenericArg::Const(self.infer.resolve_const(value)),
                region => region,
            })
            .collect();
        TraitRef {
            trait_id: trait_ref.trait_id,
            substs: self.cx.interner.substs(args),
        }
    }

    /// `T: Trait` for printing.
    pub fn display_trait_ref(&mut self, trait_ref: TraitRef) -> String {
        let self_ty = self.cx.trait_self_ty(trait_ref);
        let self_ty = self.cx.display(self_ty, Some(self.generics));
        format!("{self_ty}: {}", self.display_trait(trait_ref))
    }

    /// `Trait<A, B>` for printing, without the `Self` type.
    pub fn display_trait(&mut self, trait_ref: TraitRef) -> String {
        let name = self.cx.hir.traits[trait_ref.trait_id].name.to_string();
        let args: Vec<GenericArg> = self.cx.interner.args(trait_ref.substs)[1..].to_vec();
        let shown: Vec<String> = args
            .into_iter()
            .filter_map(|arg| match arg {
                GenericArg::Ty(ty) => Some(self.cx.display(ty, Some(self.generics))),
                GenericArg::Const(value) => Some(match value {
                    bluing_ty::ty::Const::Value(value) => value.to_string(),
                    _ => "_".to_owned(),
                }),
                GenericArg::Region(_) => None,
            })
            .collect();
        if shown.is_empty() {
            name
        } else {
            format!("{name}<{}>", shown.join(", "))
        }
    }

    fn report_unsatisfied(&mut self, obligation: &Obligation, trait_ref: TraitRef) {
        let self_ty = self.cx.trait_self_ty(trait_ref);
        if Some(trait_ref.trait_id) == self.cx.lang_trait("sized") {
            let message = format!(
                "the size of values of type `{}` cannot be known at compile time",
                self.cx.display(self_ty, Some(self.generics))
            );
            self.error(obligation, Code::Unsized, message);
            return;
        }
        let message = format!(
            "the trait bound `{}` is not satisfied",
            self.display_trait_ref(trait_ref)
        );
        self.error(obligation, Code::TraitBound, message);
    }

    fn report_overflow(&mut self, obligation: &Obligation, trait_ref: TraitRef) {
        let message = format!(
            "overflow evaluating the requirement `{}`",
            self.display_trait_ref(trait_ref)
        );
        self.error(obligation, Code::TraitBound, message);
    }

    pub fn error(&mut self, obligation: &Obligation, code: Code, message: String) {
        self.cx.diagnostics.push(Diagnostic::new(
            obligation.file,
            obligation.range,
            code,
            message,
        ));
    }
}

/// Fresh arguments for the generic parameters of `owner` (its parents'
/// included): erased lifetimes, and new type and constant variables.
pub fn fresh_substs(cx: &mut TyCx<'_>, infer: &mut InferCtxt, owner: GenericOwner) -> Substs {
    let generics = generics_of(cx.hir, owner);
    let args = generics
        .params
        .iter()
        .map(|param| match param.kind {
            ParamKind::Lifetime => GenericArg::Region(Region::Erased),
            ParamKind::Type { .. } => GenericArg::Ty(infer.new_ty_var(&mut cx.interner)),
            ParamKind::Const { .. } => GenericArg::Const(infer.new_const_var()),
        })
        .collect();
    cx.interner.substs(args)
}

/// The trait predicates of `owner` (and its parents) with `substs`
/// substituted, lifetimes erased, and where each was written.
pub fn instantiate_predicates(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(TraitRef, TextRange)> {
    let clauses = cx.predicates_with_parents(owner);
    instantiate_clauses(cx, clauses, substs)
}

/// The trait predicates `owner` states itself, without its parent's, with
/// `substs` substituted.
pub fn instantiate_own_predicates(
    cx: &mut TyCx<'_>,
    owner: GenericOwner,
    substs: Substs,
) -> Vec<(TraitRef, TextRange)> {
    let clauses = cx.own_predicates(owner);
    instantiate_clauses(cx, clauses, substs)
}

fn instantiate_clauses(
    cx: &mut TyCx<'_>,
    clauses: Vec<bluing_ty::predicates::Clause>,
    substs: Substs,
) -> Vec<(TraitRef, TextRange)> {
    clauses
        .into_iter()
        .map(|clause| match clause.predicate {
            Predicate::Trait(trait_ref) => {
                let substs =
                    bluing_ty::fold::subst_substs(&mut cx.interner, trait_ref.substs, substs);
                let substs = fold_substs(&mut EraseRegions(&mut cx.interner), substs);
                (
                    TraitRef {
                        trait_id: trait_ref.trait_id,
                        substs,
                    },
                    clause.range,
                )
            }
        })
        .collect()
}

/// The where clauses that hold inside `owner`, with their supertraits,
/// lifetimes erased.
pub fn param_env(cx: &mut TyCx<'_>, owner: GenericOwner) -> Vec<TraitRef> {
    let identity = cx.identity_substs(owner);
    let trait_refs = instantiate_predicates(cx, owner, identity)
        .into_iter()
        .map(|(trait_ref, _)| trait_ref)
        .collect();
    let elaborated = cx.elaborate(trait_refs);
    elaborated
        .into_iter()
        .map(|trait_ref| TraitRef {
            trait_id: trait_ref.trait_id,
            substs: fold_substs(&mut EraseRegions(&mut cx.interner), trait_ref.substs),
        })
        .collect()
}

/// Whether `ty` is (or contains) the error type, which every obligation on
/// it is taken to satisfy.
pub fn references_error(cx: &TyCx<'_>, ty: Ty) -> bool {
    let mut found = false;
    crate::infer::visit(&cx.interner, ty, &mut |kind| {
        found |= matches!(kind, TyKind::Error);
    });
    found
}

/// What a type needs to be well-formed: the bounds of every struct and enum
/// in it hold for their arguments, and array, slice and tuple elements (all
/// but a tuple's last) are sized.
pub fn wf_obligations(cx: &mut TyCx<'_>, ty: Ty) -> Vec<TraitRef> {
    let mut adts = Vec::new();
    let mut sized = Vec::new();
    let interner = &cx.interner;
    crate::infer::visit(interner, ty, &mut |kind| match kind {
        TyKind::Adt(adt, substs) => adts.push((*adt, *substs)),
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
                .map(|(trait_ref, _)| trait_ref),
        );
    }
    if let Some(trait_id) = cx.lang_trait("sized") {
        for element in sized {
            let substs = cx.interner.substs(vec![GenericArg::Ty(element)]);
            obligations.push(TraitRef { trait_id, substs });
        }
    }
    obligations
}
