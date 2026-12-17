//! The types of range patterns, once a body's types are final.

use bluing_base::Code;
use bluing_hir::body::Pat;
use bluing_ty::ty::TyKind;

use crate::fn_ctxt::FnCtxt;

impl FnCtxt<'_, '_> {
    /// Checks that each range pattern matches a `char` or number (E0029,
    /// rustc's `check_pat_range`). Runs after [`FnCtxt::finish`], on final
    /// types; THIR checks that a range is not empty.
    pub fn check_range_pats(&mut self) {
        let body = self.body;
        for (pat, kind) in body.pats.iter() {
            if !matches!(kind, Pat::Range { .. }) {
                continue;
            }
            let ty = self.results.pat_tys[pat];
            if !matches!(
                self.kind(ty),
                TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Error
            ) {
                let message = format!(
                    "only `char` and numeric types are allowed in range patterns, found `{}`",
                    self.display(ty)
                );
                let range = self.pat_range(pat);
                self.error(range, Code::Pattern, message);
            }
        }
    }
}
