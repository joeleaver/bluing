//! Completing a body's types: literal fallback, types that cannot be
//! inferred, literals that do not fit their type, and writing back resolved
//! types.

use bluing_base::Code;
use bluing_base::lint::Lint;
use bluing_hir::body::UnaryOp;
use bluing_ty::layout;
use bluing_ty::ty::{FloatTy, InferTy, Ty, TyKind};
use std::collections::BTreeSet;

use crate::fn_ctxt::FnCtxt;
use crate::infer::visit;

impl FnCtxt<'_, '_> {
    pub fn finish(&mut self) {
        self.select_obligations();
        // Integer and float literal variables nothing decided fall back to
        // `i32` and `f64`.
        let tys: Vec<Ty> = self
            .results
            .expr_tys
            .values()
            .chain(self.results.pat_tys.values())
            .chain(self.results.local_tys.values())
            .copied()
            .collect();
        for ty in tys {
            let resolved = self.resolve(ty);
            let mut literal_vars = Vec::new();
            visit(&self.cx.interner, resolved, &mut |kind| {
                if let TyKind::Infer(InferTy::Int(_) | InferTy::Float(_)) = kind {
                    literal_vars.push(kind.clone());
                }
            });
            for kind in literal_vars {
                let var = self.intern(kind);
                self.infer.fall_back(&mut self.cx.interner, var);
            }
        }

        // A type variable only values of type `!` flowed into is `!`
        // (edition 2024's fallback).
        for var in std::mem::take(&mut self.diverging_vars) {
            if let TyKind::Infer(InferTy::Ty(_)) = self.kind(var) {
                let never = self.intern(TyKind::Never);
                self.unify(var, never);
            }
        }

        // What the fallback decided may let more obligations be proved.
        self.select_obligations();
        // Casts are checked once the types are known, as in rustc.
        self.check_casts();
        self.select_obligations();

        // Any type variable left could not be inferred. Report the first,
        // where it first appears, unless the body has errors already, as
        // rustc's writeback does (its report taints the body, so one per
        // body).
        let mut reported: BTreeSet<Var> = BTreeSet::new();
        let exprs: Vec<_> = self.results.expr_tys.iter().map(|(e, &t)| (e, t)).collect();
        let mut by_position: Vec<_> = exprs
            .into_iter()
            .map(|(expr, ty)| (self.expr_range(expr), expr, ty))
            .collect();
        by_position.sort_by_key(|(range, ..)| (range.start(), range.end()));
        for (range, expr, ty) in by_position {
            let resolved = self.resolve(ty);
            let unknown = unknown_vars(&self.cx.interner, resolved);
            if let Some(&var) = unknown.first()
                && reported.insert(var)
                && !self.has_errors()
            {
                let message = match var {
                    Var::Ty(_) => format!(
                        "type annotations needed: cannot infer the type `{}`",
                        self.display(resolved)
                    ),
                    Var::Const(_) => {
                        "type annotations needed: cannot infer the value of a const parameter"
                            .to_owned()
                    }
                };
                self.error(range, Code::Inference, message);
            }
            let ty = self.final_ty(ty);
            self.results.expr_tys.insert(expr, ty);
        }
        // A binding's type may be unknown without any expression using it.
        let mut pats: Vec<_> = self
            .results
            .pat_tys
            .iter()
            .map(|(p, &t)| {
                (
                    self.body.pat_ranges.get(p).copied().unwrap_or_default(),
                    p,
                    t,
                )
            })
            .collect();
        pats.sort_by_key(|(range, ..)| (range.start(), range.end()));
        for (range, pat, ty) in pats {
            let resolved = self.resolve(ty);
            let unknown = unknown_vars(&self.cx.interner, resolved);
            if let Some(&var) = unknown.first()
                && reported.insert(var)
                && !self.has_errors()
            {
                let message = match var {
                    Var::Ty(_) => format!(
                        "type annotations needed: cannot infer the type `{}`",
                        self.display(resolved)
                    ),
                    Var::Const(_) => {
                        "type annotations needed: cannot infer the value of a const parameter"
                            .to_owned()
                    }
                };
                self.error(range, Code::Inference, message);
            }
            let ty = self.final_ty(ty);
            self.results.pat_tys.insert(pat, ty);
        }
        self.report_ambiguous_obligations(&reported);
        let locals: Vec<_> = self
            .results
            .local_tys
            .iter()
            .map(|(l, &t)| (l, t))
            .collect();
        for (local, ty) in locals {
            let ty = self.final_ty(ty);
            self.results.local_tys.insert(local, ty);
        }
        let operators: Vec<_> = self
            .results
            .overloaded
            .iter()
            .map(|(e, &m)| (e, m))
            .collect();
        for (expr, (method, substs)) in operators {
            let substs = self.final_substs(substs);
            self.results.overloaded.insert(expr, (method, substs));
        }
        let calls: Vec<_> = self
            .results
            .call_substs
            .iter()
            .map(|(e, &s)| (e, s))
            .collect();
        for (expr, substs) in calls {
            let substs = self.final_substs(substs);
            self.results.call_substs.insert(expr, substs);
        }
        let adjusted: Vec<_> = self
            .results
            .pat_adjustments
            .iter()
            .map(|(p, _)| p)
            .collect();
        for pat in adjusted {
            let tys = std::mem::take(&mut self.results.pat_adjustments[pat]);
            let tys = tys.into_iter().map(|ty| self.final_ty(ty)).collect();
            self.results.pat_adjustments.insert(pat, tys);
        }
        let fru: Vec<_> = self
            .results
            .fru_field_tys
            .iter()
            .map(|(e, tys)| (e, tys.clone()))
            .collect();
        for (expr, tys) in fru {
            let tys = tys.into_iter().map(|ty| self.final_ty(ty)).collect();
            self.results.fru_field_tys.insert(expr, tys);
        }
        let adjusted: Vec<_> = self
            .results
            .adjustments
            .iter()
            .map(|(e, adjustment)| (e, adjustment.clone()))
            .collect();
        for (expr, mut adjustment) in adjusted {
            for deref in &mut adjustment.derefs {
                deref.target = self.final_ty(deref.target);
            }
            adjustment.target = adjustment.target.map(|ty| self.final_ty(ty));
            self.results.adjustments.insert(expr, adjustment);
        }

        self.check_literals();
        for expr in std::mem::take(&mut self.deferred_negations) {
            let ty = self.results.expr_tys[expr];
            if matches!(self.cx.interner.kind(ty), TyKind::Uint(_)) {
                self.cannot_apply_unary(expr, UnaryOp::Neg, ty);
            }
        }
    }

    /// The obligations still unproved need more type information than the
    /// body gives, unless a type they mention was already reported unknown.
    fn report_ambiguous_obligations(&mut self, reported: &BTreeSet<Var>) {
        let mut fulfillment = std::mem::take(&mut self.fulfillment);
        let pending = fulfillment.take_pending(&mut self.solver());
        // As in rustc, a body with errors does not also report what it
        // leaves ambiguous: that is usually a consequence.
        if self.cx.diagnostics.len() > self.reported_before {
            return;
        }
        for obligation in pending {
            let mut vars = Vec::new();
            let mut has_error = false;
            for ty in predicate_tys(&self.cx.interner, obligation.predicate) {
                vars.extend(unknown_vars(&self.cx.interner, ty));
                has_error |= crate::traits::references_error(self.cx, ty);
            }
            if has_error || vars.iter().any(|var| reported.contains(var)) {
                continue;
            }
            let shown = self.solver().display_predicate(obligation.predicate);
            let message = format!("type annotations needed: cannot satisfy `{shown}`");
            self.error(obligation.range, Code::Inference, message);
        }
    }

    /// A fully resolved type, its lifetimes erased (left for borrow
    /// checking); anything still unknown becomes an error type (and was
    /// reported).
    fn final_ty(&mut self, ty: Ty) -> Ty {
        let resolved = self.resolve(ty);
        let mut has_var = !unknown_vars(&self.cx.interner, resolved).is_empty();
        visit(&self.cx.interner, resolved, &mut |kind| {
            has_var |= matches!(kind, TyKind::Infer(_));
        });
        if has_var {
            self.cx.interner.error()
        } else {
            self.erase_regions(resolved)
        }
    }

    /// Arguments with every type resolved, as [`Self::final_ty`].
    fn final_substs(&mut self, substs: bluing_ty::ty::Substs) -> bluing_ty::ty::Substs {
        use bluing_ty::ty::{Const, GenericArg};
        let args: Vec<GenericArg> = self.cx.interner.args(substs).to_vec();
        let args = args
            .into_iter()
            .map(|arg| match arg {
                GenericArg::Ty(ty) => GenericArg::Ty(self.final_ty(ty)),
                GenericArg::Const(value) => match self.infer.resolve_const(value) {
                    Const::Infer(_) => GenericArg::Const(Const::Error),
                    value => GenericArg::Const(value),
                },
                GenericArg::Region(_) => GenericArg::Region(bluing_ty::ty::Region::Erased),
            })
            .collect();
        self.cx.interner.substs(args)
    }

    /// Literals that do not fit their final type (rustc's
    /// `overflowing_literals`, denied by default; an allowed one wraps).
    fn check_literals(&mut self) {
        for (expr, value, negated) in std::mem::take(&mut self.int_literals) {
            let ty = self.results.expr_tys[expr];
            let kind = self.cx.interner.kind(ty).clone();
            if !layout::int_fits_signed(&kind, value, negated) {
                let range = self.expr_range(expr);
                let message = format!("literal out of range for `{}`", self.display(ty));
                self.lint(range, Lint::OverflowingLiterals, message);
            }
        }
        for (expr, text) in std::mem::take(&mut self.float_literals) {
            let ty = self.results.expr_tys[expr];
            let fits = match (self.cx.interner.kind(ty), text.parse::<f64>()) {
                (TyKind::Float(FloatTy::F32), Ok(value)) => (value as f32).is_finite(),
                (TyKind::Float(FloatTy::F64), Ok(value)) => value.is_finite(),
                _ => true,
            };
            if !fits {
                let range = self.expr_range(expr);
                let message = format!("literal out of range for `{}`", self.display(ty));
                self.lint(range, Lint::OverflowingLiterals, message);
            }
        }
    }
}

/// An inference variable nothing decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Var {
    Ty(u32),
    Const(u32),
}

/// The type and constant variables left in a resolved type.
fn unknown_vars(interner: &bluing_ty::ty::Interner, ty: Ty) -> Vec<Var> {
    use bluing_ty::ty::{Const, GenericArg};
    let mut vars = Vec::new();
    visit(interner, ty, &mut |kind| match kind {
        TyKind::Infer(InferTy::Ty(var)) => vars.push(Var::Ty(*var)),
        TyKind::Array(_, Const::Infer(var)) => vars.push(Var::Const(*var)),
        TyKind::Adt(_, substs) | TyKind::FnDef(_, substs) => {
            for arg in interner.args(*substs) {
                if let GenericArg::Const(Const::Infer(var)) = arg {
                    vars.push(Var::Const(*var));
                }
            }
        }
        _ => {}
    });
    vars
}

/// The types a predicate mentions.
fn predicate_tys(
    interner: &bluing_ty::ty::Interner,
    predicate: bluing_ty::predicates::Predicate,
) -> Vec<Ty> {
    use bluing_ty::predicates::Predicate;
    use bluing_ty::ty::GenericArg;
    let (substs, extra) = match predicate {
        Predicate::Trait(trait_ref) => (trait_ref.substs, None),
        Predicate::Projection(projection) => (projection.alias.substs, Some(projection.ty)),
    };
    interner
        .args(substs)
        .iter()
        .filter_map(|arg| match arg {
            GenericArg::Ty(ty) => Some(*ty),
            _ => None,
        })
        .chain(extra)
        .collect()
}
