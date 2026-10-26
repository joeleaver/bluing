//! Automatic dereferencing, as method calls, field access and indexing do
//! it: through references, and through `Deref` impls.

use bluing_base::TextRange;
use bluing_hir::body::ExprId;
use bluing_ty::TraitRef;
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{AliasTy, GenericArg, InferTy, Mutability, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::DerefStep;

/// How many dereferences autoderef tries, as rustc's recursion limit.
pub const LIMIT: usize = 128;

/// A type autoderef reaches, and how (none for the first).
#[derive(Clone, Copy)]
pub struct Step {
    pub ty: Ty,
    pub how: Option<DerefStep>,
}

impl FnCtxt<'_, '_> {
    /// The types `ty` dereferences to, starting with itself. It stops at a
    /// type that cannot be dereferenced, or that is not known yet.
    pub fn autoderef(&mut self, ty: Ty, range: TextRange) -> Vec<Step> {
        let mut steps = vec![Step {
            ty: self.structurally_resolve(ty),
            how: None,
        }];
        loop {
            let current = steps.last().expect("there is a first step").ty;
            let Some((next, how)) = self.deref_step(current) else {
                return steps;
            };
            if steps.len() > LIMIT {
                self.report_deref_limit(ty, range);
                return steps;
            }
            steps.push(Step {
                ty: next,
                how: Some(how),
            });
        }
    }

    /// What `ty` dereferences to, and how: through a reference, or a
    /// `Deref` impl that may apply.
    pub fn deref_step(&mut self, ty: Ty) -> Option<(Ty, DerefStep)> {
        let (next, how) = match self.kind(ty) {
            TyKind::Ref(_, pointee, _) => (pointee, DerefStep::Builtin),
            TyKind::Adt(..) | TyKind::Param(_) | TyKind::Alias(_) => (
                self.overloaded_deref_target(ty)?,
                DerefStep::Overloaded(Mutability::Not),
            ),
            _ => return None,
        };
        Some((self.structurally_resolve(next), how))
    }

    /// What `ty` dereferences to through a `Deref` impl that may apply.
    fn overloaded_deref_target(&mut self, ty: Ty) -> Option<Ty> {
        let trait_id = self.cx.lang_trait("deref")?;
        let substs = self.cx.interner.substs(vec![GenericArg::Ty(ty)]);
        let trait_ref = TraitRef { trait_id, substs };
        if !self.solver().may_hold(Predicate::Trait(trait_ref)) {
            return None;
        }
        let target = self
            .cx
            .trait_assoc_type(trait_id, &bluing_hir::Name::new("Target"))?;
        let alias = self.intern(TyKind::Alias(AliasTy {
            item: target,
            substs,
        }));
        let (target, _) = self.solver().normalize(alias, 0);
        if matches!(self.kind(target), TyKind::Infer(InferTy::Ty(_))) {
            return None;
        }
        Some(target)
    }

    /// Records that `expr`'s value is dereferenced along `steps[1..=count]`,
    /// requiring the `Deref` impls the overloaded ones use.
    pub fn apply_autoderef(
        &mut self,
        expr: ExprId,
        steps: &[Step],
        count: usize,
        range: TextRange,
    ) {
        let mut derefs = Vec::new();
        for window in steps[..=count].windows(2) {
            let how = window[1]
                .how
                .expect("later steps say how they were reached");
            if let DerefStep::Overloaded(_) = how {
                self.require_lang(window[0].ty, "deref", range);
            }
            derefs.push(how);
        }
        if !derefs.is_empty() {
            self.results.adjustments.entry(expr).or_default().derefs = derefs;
        }
    }

    /// Requires `DerefMut` for the overloaded dereferences of `expr`'s
    /// value, which is used as a mutable place.
    pub fn make_derefs_mutable(&mut self, expr: ExprId, steps_from: Ty, range: TextRange) {
        let Some(adjustment) = self.results.adjustments.get(expr).cloned() else {
            return;
        };
        let mut ty = steps_from;
        let mut derefs = adjustment.derefs.clone();
        for step in &mut derefs {
            if let DerefStep::Overloaded(_) = step {
                self.require_lang(ty, "deref_mut", range);
                *step = DerefStep::Overloaded(Mutability::Mut);
            }
            let steps = self.autoderef(ty, range);
            ty = match steps.get(1) {
                Some(next) => next.ty,
                None => break,
            };
        }
        self.results.adjustments.entry(expr).or_default().derefs = derefs;
    }
}
