//! A call's arguments, as rustc's `check_argument_types`: what the call's
//! context expects its result to be tells, speculatively, what to expect
//! of each argument; each argument is checked with that expectation and
//! coerced to the expected type, which the parameter's type must then
//! equal. So `Some(f)` where `Option<fn()>` is expected makes the
//! function item `f` a function pointer.

use bluing_hir::body::ExprId;
use bluing_ty::ty::{Mutability, Ty};

use crate::fn_ctxt::{Expectation, FnCtxt};
use crate::results::AutoBorrow;
use crate::traits::{Fulfillment, Obligation};

impl FnCtxt<'_, '_> {
    /// Checks `args` against the parameter types `formal_inputs` of a
    /// callee returning `formal_output`, and their number.
    pub fn check_argument_types(
        &mut self,
        expr: ExprId,
        formal_inputs: &[Ty],
        formal_output: Ty,
        expected: Expectation,
        args: &[ExprId],
    ) {
        let formal_output = self.resolve_vars_with_obligations(formal_output);
        let expected_inputs = expected
            .only_has_type()
            .and_then(|expected_output| {
                self.expected_inputs_for_expected_output(
                    expr,
                    formal_inputs,
                    formal_output,
                    expected_output,
                )
            })
            .unwrap_or_else(|| formal_inputs.to_vec());
        if formal_inputs.len() != args.len() {
            let range = self.expr_range(expr);
            let message = format!(
                "this function takes {} argument{} but {} were supplied",
                formal_inputs.len(),
                if formal_inputs.len() == 1 { "" } else { "s" },
                args.len()
            );
            self.error(range, bluing_base::Code::ArgCount, message);
        }
        for (index, &arg) in args.iter().enumerate() {
            let (Some(&formal), Some(&expected_input)) =
                (formal_inputs.get(index), expected_inputs.get(index))
            else {
                self.check_expr(arg);
                continue;
            };
            // 1. The argument, with what is expected of it.
            let expectation = self.rvalue_hint(expected_input);
            let checked = self.check_expr_with(arg, expectation);
            // 2. Coerced to the most detailed type it could be: the expected
            //    one, or else the parameter's.
            let coerced = expectation.only_has_type().unwrap_or(formal);
            let coerced = self.resolve_vars_with_obligations(coerced);
            if !self.coerce(arg, checked, coerced) {
                continue;
            }
            // 3. Which the parameter's type must be.
            let range = self.coercion_range(arg);
            self.demand_eq(range, formal, coerced);
            // A reborrowed argument's borrow is two-phase.
            if let Some(adjustment) = self.results.adjustments.get_mut(arg)
                && adjustment.borrow == Some(AutoBorrow::Ref(Mutability::Mut))
            {
                adjustment.two_phase = true;
            }
        }
    }

    /// The argument types the call's expected result type implies (rustc's
    /// expectation step of `check_argument_types`): the callee's result
    /// made a subtype of the expected one speculatively, and the parameter
    /// types well-formed, the parameter types as that leaves them, the
    /// variables it made fresh; `None` if that fails.
    fn expected_inputs_for_expected_output(
        &mut self,
        expr: ExprId,
        formal_inputs: &[Ty],
        formal_output: Ty,
        expected_output: Ty,
    ) -> Option<Vec<Ty>> {
        let counts = self.infer.var_counts();
        let snapshot = self.infer.snapshot();
        let found = self.speculative_inputs(expr, formal_inputs, formal_output, expected_output);
        self.infer.rollback_to(snapshot);
        let found = found?;
        Some(
            (found.into_iter())
                .map(|ty| self.infer.fudge(&mut self.cx.interner, counts, ty))
                .collect(),
        )
    }

    fn speculative_inputs(
        &mut self,
        expr: ExprId,
        formal_inputs: &[Ty],
        formal_output: Ty,
        expected_output: Ty,
    ) -> Option<Vec<Ty>> {
        if !self.sub(formal_output, expected_output) {
            return None;
        }
        // Expected types that are not well-formed would mislead inference.
        let range = self.expr_range(expr);
        let mut fulfillment = Fulfillment::default();
        for &ty in formal_inputs {
            for predicate in crate::traits::wf_obligations(self.cx, ty) {
                fulfillment.register(Obligation {
                    predicate,
                    file: self.body.file,
                    range,
                    depth: 0,
                });
            }
        }
        if !fulfillment.evaluate_where_possible(&mut self.solver()) {
            return None;
        }
        Some(formal_inputs.iter().map(|&ty| self.resolve(ty)).collect())
    }

    /// `ty` with what inference knows, after proving what obligations can
    /// be (rustc's `resolve_vars_with_obligations`).
    pub fn resolve_vars_with_obligations(&mut self, ty: Ty) -> Ty {
        let ty = self.resolve(ty);
        if !self
            .cx
            .interner
            .flags(ty)
            .intersects(bluing_ty::ty::TypeFlags::HAS_INFER)
        {
            return ty;
        }
        self.select_obligations();
        self.resolve(ty)
    }
}
