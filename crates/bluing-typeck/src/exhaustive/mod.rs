//! Exhaustiveness and refutability checking, after a body's types are
//! final: a `match` must cover every value of its scrutinee, and the
//! patterns of `let` statements and parameters must match every value.
//! Patterns elsewhere (`if let`, `while let`, `let ... else`) are taken
//! apart too, for the checks of range patterns and constants.

mod ctor;
mod inhabited;
mod lower;
mod usefulness;
mod witness;

use std::collections::BTreeMap;

use bluing_base::{Code, TextRange};
use bluing_hir::DefId;
use bluing_hir::body::{Body, BodyOwner, Expr, ExprId, PatId, PathExpr, Stmt, UnaryOp};
use bluing_hir::resolve::Res;
use bluing_ty::ty::Ty;

use crate::fn_ctxt::FnCtxt;
use usefulness::{DeconPat, Place};

pub struct MatchCx<'f, 'cx, 'a> {
    fcx: &'f mut FnCtxt<'cx, 'a>,
    /// Every body, for the values of constants.
    bodies: &'f BTreeMap<BodyOwner, Body>,
    /// Whether a pattern being taken apart had an error reported already;
    /// the patterns it belongs to are then not checked.
    tainted: bool,
    /// The types whose inhabitedness is being decided.
    visiting: Vec<Ty>,
}

/// Where a pattern that must be irrefutable is.
#[derive(Clone, Copy)]
enum Irrefutable {
    Let,
    Param,
    Assignment,
}

impl FnCtxt<'_, '_> {
    /// Checks the matches and patterns of the body. Runs after
    /// [`FnCtxt::finish`], on final types.
    pub fn check_matches(&mut self, bodies: &BTreeMap<BodyOwner, Body>) {
        let body = self.body;
        let mut mcx = MatchCx {
            fcx: self,
            bodies,
            tainted: false,
            visiting: Vec::new(),
        };
        for &param in &body.params {
            mcx.check_irrefutable(param, true, Irrefutable::Param);
        }
        for (_, kind) in body.exprs.iter() {
            match kind {
                Expr::Match { scrutinee, arms } => {
                    let pats: Vec<PatId> = arms.iter().map(|arm| arm.pat).collect();
                    let unguarded: Vec<bool> = arms.iter().map(|arm| arm.guard.is_none()).collect();
                    mcx.check_match(*scrutinee, &pats, &unguarded);
                }
                Expr::Let { pat, .. } => {
                    mcx.lower_pat(*pat);
                }
                Expr::Block(block) => {
                    for stmt in &block.stmts {
                        if let Stmt::Let {
                            pat,
                            init,
                            else_branch,
                            from_assignment,
                            ..
                        } = stmt
                        {
                            if else_branch.is_some() {
                                mcx.lower_pat(*pat);
                            } else {
                                let valid = init.is_none_or(|init| mcx.is_known_valid(init));
                                let place = match from_assignment {
                                    true => Irrefutable::Assignment,
                                    false => Irrefutable::Let,
                                };
                                mcx.check_irrefutable(*pat, valid, place);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

impl MatchCx<'_, '_, '_> {
    fn check_match(&mut self, scrutinee: ExprId, pats: &[PatId], unguarded: &[bool]) {
        self.tainted = false;
        let lowered: Vec<DeconPat> = pats.iter().map(|&pat| self.lower_pat(pat)).collect();
        let ty = self.fcx.results.expr_tys[scrutinee];
        if self.tainted || matches!(self.fcx.kind(ty), bluing_ty::ty::TyKind::Error) {
            return;
        }
        // Arms with guards may not match, so they cover nothing.
        let rows: Vec<&DeconPat> = lowered
            .iter()
            .zip(unguarded)
            .filter(|(_, unguarded)| **unguarded)
            .map(|(pat, _)| pat)
            .collect();
        let place = Place {
            ty,
            valid: self.is_known_valid(scrutinee),
            is_scrutinee: true,
        };
        let witnesses = self.witnesses(&rows, place);
        if witnesses.is_empty() {
            return;
        }
        let range = self.fcx.expr_range(scrutinee);
        let message = if pats.is_empty() {
            format!(
                "non-exhaustive patterns: type `{}` is non-empty",
                self.fcx.display(ty)
            )
        } else {
            format!(
                "non-exhaustive patterns: {} not covered",
                self.witness_list(&witnesses)
            )
        };
        self.fcx.error(range, Code::NonExhaustive, message);
    }

    /// Checks that `pat` matches every value of its type. `valid` says
    /// whether the matched place is known to hold a valid value.
    fn check_irrefutable(&mut self, pat: PatId, valid: bool, place_kind: Irrefutable) {
        self.tainted = false;
        let lowered = self.lower_pat(pat);
        if self.tainted {
            return;
        }
        let place = Place {
            ty: lowered.ty,
            valid,
            is_scrutinee: true,
        };
        let witnesses = self.witnesses(&[&lowered], place);
        if witnesses.is_empty() {
            return;
        }
        let what = match place_kind {
            Irrefutable::Let => "local binding",
            Irrefutable::Param => "function argument",
            Irrefutable::Assignment => "assignment",
        };
        let message = format!(
            "refutable pattern in {what}: {} not covered",
            self.witness_list(&witnesses)
        );
        let range: TextRange = self.fcx.pat_range(pat);
        self.fcx.error(range, Code::NonExhaustive, message);
    }

    /// Whether the place `expr` denotes is known to hold a valid value. A
    /// place behind a reference or pointer (or a static, which is one) may
    /// not, so empty types there still need arms; values always are.
    fn is_known_valid(&self, expr: ExprId) -> bool {
        let body = self.fcx.body;
        let derefs = |base: ExprId| {
            self.fcx
                .results
                .adjustments
                .get(base)
                .is_some_and(|adjustment| !adjustment.derefs.is_empty())
        };
        match &body.exprs[expr] {
            Expr::Unary {
                op: UnaryOp::Deref, ..
            } => false,
            Expr::Field { base, .. } | Expr::Index { base, .. } => {
                !derefs(*base) && self.is_known_valid(*base)
            }
            Expr::Path(PathExpr::Item(path)) => !matches!(
                body.path_res(path).map(|res| res.base),
                Some(Res::Def(DefId::Static(_)))
            ),
            _ => true,
        }
    }
}
