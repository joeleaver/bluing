//! Patterns, with the references default binding modes dereference made
//! explicit, and constants as the patterns of their values
//! ([`super::const_to_pat`]).

use std::collections::HashSet;

use bluing_hir::body::{LocalId, Pat as HirPat, PatId};
use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{Ty, TyKind};

use super::Builder;
use crate::thir::{FieldPat, Pat, PatKind};

impl Builder<'_, '_> {
    /// A whole pattern (of a `let`, parameter, arm or condition).
    pub(super) fn pat_top(&mut self, pat: PatId) -> Pat {
        let mut seen = HashSet::new();
        self.pat(pat, &mut seen)
    }

    fn pat(&mut self, pat: PatId, seen: &mut HashSet<LocalId>) -> Pat {
        let ty = self.results.pat_tys[pat];
        let range = self.body.pat_ranges.get(pat).copied().unwrap_or_default();
        let kind = self.pat_kind(pat, ty, seen);
        let mut lowered = Pat { ty, range, kind };
        // Each reference a default binding mode dereferenced, innermost
        // last.
        if let Some(outer) = self.results.pat_adjustments.get(pat) {
            for &ref_ty in outer.iter().rev() {
                lowered = Pat {
                    ty: ref_ty,
                    range,
                    kind: PatKind::Deref {
                        subpattern: Box::new(lowered),
                    },
                };
            }
        }
        lowered
    }

    fn pat_kind(&mut self, pat: PatId, ty: Ty, seen: &mut HashSet<LocalId>) -> PatKind {
        let body = self.body;
        let range = body.pat_ranges.get(pat).copied().unwrap_or_default();
        match &body.pats[pat] {
            HirPat::Missing => unreachable!("THIR is only built for bodies without errors"),
            HirPat::Wild => PatKind::Wild,
            HirPat::Bind { local, subpat, .. } => PatKind::Binding {
                local: *local,
                var_ty: self.results.local_tys[*local],
                mode: self.results.binding_modes[pat],
                mutable: body.locals[*local].mutable,
                subpattern: subpat.map(|sub| Box::new(self.pat(sub, seen))),
                is_primary: seen.insert(*local),
                lint_root: self.lint_root(range),
            },
            HirPat::Tuple { elements, rest } => {
                let TyKind::Tuple(list) = self.cx.interner.kind(ty) else {
                    unreachable!("a tuple pattern has a tuple type")
                };
                let arity = self.cx.interner.tys(*list).len();
                PatKind::Leaf {
                    subpatterns: self.spread(elements, *rest, arity, seen),
                }
            }
            HirPat::TupleStruct { elements, rest, .. } => {
                let owner = self.results.pat_owners[pat];
                let arity = self.field_count(owner);
                let subpatterns = self.spread(elements, *rest, arity, seen);
                self.owner_pat(owner, ty, subpatterns)
            }
            HirPat::Struct { fields, .. } => {
                let owner = self.results.pat_owners[pat];
                let subpatterns = fields
                    .iter()
                    .map(|field| FieldPat {
                        field: self.field_index(owner, &field.name),
                        pattern: self.pat(field.pat, seen),
                    })
                    .collect();
                self.owner_pat(owner, ty, subpatterns)
            }
            HirPat::Path(expr) => match self.results.pat_owners.get(pat) {
                Some(&owner) => self.owner_pat(owner, ty, Vec::new()),
                None => self.lower_pat_expr(*expr, ty, range),
            },
            HirPat::Lit(expr) => self.lower_pat_expr(*expr, ty, range),
            HirPat::Range {
                start,
                end,
                inclusive,
            } => self.range_pat(range, ty, *start, *end, *inclusive),
            HirPat::Ref { pat: inner, .. } => PatKind::Deref {
                subpattern: Box::new(self.pat(*inner, seen)),
            },
            HirPat::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let prefix = prefix.iter().map(|&p| self.pat(p, seen)).collect();
                let slice = rest.map(|p| Box::new(self.pat(p, seen)));
                let suffix = suffix.iter().map(|&p| self.pat(p, seen)).collect();
                match self.cx.interner.kind(ty) {
                    TyKind::Array(..) => PatKind::Array {
                        prefix,
                        slice,
                        suffix,
                    },
                    _ => PatKind::Slice {
                        prefix,
                        slice,
                        suffix,
                    },
                }
            }
            HirPat::Or(alternatives) => PatKind::Or {
                pats: alternatives.iter().map(|&p| self.pat(p, seen)).collect(),
            },
        }
    }

    /// The fields of a tuple pattern with `..` at `rest`, numbered by the
    /// field each matches.
    fn spread(
        &mut self,
        elements: &[PatId],
        rest: Option<usize>,
        arity: usize,
        seen: &mut HashSet<LocalId>,
    ) -> Vec<FieldPat> {
        let split = rest.unwrap_or(elements.len());
        let skipped = arity - elements.len();
        elements
            .iter()
            .enumerate()
            .map(|(position, &element)| FieldPat {
                field: if position < split {
                    position
                } else {
                    position + skipped
                },
                pattern: self.pat(element, seen),
            })
            .collect()
    }

    fn owner_pat(&mut self, owner: FieldOwner, ty: Ty, subpatterns: Vec<FieldPat>) -> PatKind {
        match owner {
            FieldOwner::Struct(_) => PatKind::Leaf { subpatterns },
            FieldOwner::Variant(variant) => {
                let TyKind::Adt(_, substs) = self.cx.interner.kind(ty) else {
                    unreachable!("a variant pattern has an enum type")
                };
                PatKind::Variant {
                    variant,
                    substs: *substs,
                    subpatterns,
                }
            }
        }
    }
}
