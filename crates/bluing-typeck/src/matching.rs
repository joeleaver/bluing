//! `match` expressions and `let` conditions.

use bluing_hir::body::{ExprId, MatchArm, PatId};
use bluing_ty::ty::{Ty, TyKind};

use crate::coerce::CoerceMany;
use crate::fn_ctxt::{Expectation, FnCtxt};

impl FnCtxt<'_, '_> {
    pub fn check_match(
        &mut self,
        scrutinee: ExprId,
        arms: &[MatchArm],
        expected: Expectation,
    ) -> Ty {
        let scrutinee_ty = self.check_expr(scrutinee);
        let scrutinee_diverges = std::mem::replace(&mut self.diverges, false);
        // As in rustc, every pattern is checked before any guard or arm.
        for arm in arms {
            self.check_pat_top(arm.pat, scrutinee_ty);
        }
        if arms.is_empty() {
            // A match without arms never produces a value; exhaustiveness
            // checking makes sure the scrutinee's type has none.
            self.diverges = true;
            return self.intern(TyKind::Never);
        }
        let mut coerce = CoerceMany::new(expected.ty());
        let mut all_diverge = true;
        for arm in arms {
            self.diverges = false;
            if let Some(guard) = arm.guard {
                let bool_ty = self.cx.interner.bool();
                let ty = self.check_expr_with(guard, Expectation::Has(bool_ty));
                self.coerce(guard, ty, bool_ty);
            }
            let hint = match coerce.target() {
                Some(ty) => Expectation::Has(ty),
                None => expected,
            };
            let ty = self.check_expr_with(arm.body, hint);
            all_diverge &= self.diverges;
            let range = self.expr_range(arm.body);
            coerce.push(self, Some(arm.body), ty, range);
        }
        self.diverges = scrutinee_diverges || all_diverge;
        coerce.complete(self)
    }

    /// `let pat = scrutinee` in a condition: a `bool` that says whether the
    /// pattern matched.
    pub fn check_let_expr(&mut self, pat: PatId, scrutinee: ExprId) -> Ty {
        let ty = self.check_expr(scrutinee);
        self.check_pat_top(pat, ty);
        self.cx.interner.bool()
    }
}
