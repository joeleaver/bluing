//! Printing obligations and reporting the ones that fail.

use bluing_base::{Code, Diagnostic};
use bluing_ty::TraitRef;
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::GenericArg;

use super::{Obligation, Solver};

impl Solver<'_, '_> {
    /// `T: Trait` for printing.
    pub fn display_trait_ref(&mut self, trait_ref: TraitRef) -> String {
        let self_ty = self.cx.trait_self_ty(trait_ref);
        let self_ty = self.cx.display(self_ty, Some(self.generics));
        format!("{self_ty}: {}", self.display_trait(trait_ref))
    }

    /// `T: Trait` or `<T as Trait>::Item == U` for printing.
    pub fn display_predicate(&mut self, predicate: Predicate) -> String {
        match predicate {
            Predicate::Trait(trait_ref) => self.display_trait_ref(trait_ref),
            Predicate::Projection(projection) => {
                let alias = self
                    .cx
                    .interner
                    .intern(bluing_ty::ty::TyKind::Alias(projection.alias));
                format!(
                    "{} == {}",
                    self.cx.display(alias, Some(self.generics)),
                    self.cx.display(projection.ty, Some(self.generics))
                )
            }
        }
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

    pub(super) fn report_unsatisfied(&mut self, obligation: &Obligation, predicate: Predicate) {
        let predicate = self.normalized_for_display(predicate);
        let trait_ref = match predicate {
            Predicate::Trait(trait_ref) => trait_ref,
            Predicate::Projection(_) => {
                let message = format!(
                    "type mismatch resolving `{}`",
                    self.display_predicate(predicate)
                );
                self.error(obligation, Code::TypeMismatch, message);
                return;
            }
        };
        let self_ty = self.cx.trait_self_ty(trait_ref);
        if self.std_impls_pending(trait_ref) {
            let message = format!(
                "the standard library does not implement `{}` for `{}` yet: its traits come to `str`, slices and function pointers with milestone 6",
                self.display_trait(trait_ref),
                self.cx.display(self_ty, Some(self.generics))
            );
            self.error(obligation, Code::NotYetSupported, message);
            return;
        }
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

    /// `predicate` with its associated types normalized as far as they can
    /// be, for a message, changing nothing.
    fn normalized_for_display(&mut self, predicate: Predicate) -> Predicate {
        let Predicate::Trait(trait_ref) = predicate else {
            return predicate;
        };
        let snapshot = self.infer.snapshot();
        let (trait_ref, _) = self.normalize_trait_ref(trait_ref, 0);
        let trait_ref = TraitRef {
            trait_id: trait_ref.trait_id,
            substs: self.resolve_substs(trait_ref.substs),
        };
        self.infer.rollback_to(snapshot);
        Predicate::Trait(trait_ref)
    }

    /// Whether `trait_ref` is a trait of the standard library on a type the
    /// library cannot implement traits for yet: `str`, slices and function
    /// pointers (behind references), which need the library of milestone 6;
    /// and `Termination` for `Result` and `!`, which need `Debug` and impls
    /// for `!` (milestone 6).
    pub(super) fn std_impls_pending(&mut self, trait_ref: TraitRef) -> bool {
        let hir = self.cx.hir;
        let krate = hir.modules[hir.traits[trait_ref.trait_id].module].krate;
        // `Sized`, `Copy` and `Clone` are complete for every type.
        if self.cx.graph[krate].kind != bluing_hir::CrateKind::Library
            || self.is_builtin_trait(trait_ref)
        {
            return false;
        }
        let mut ty = self.cx.trait_self_ty(trait_ref);
        if self.cx.lang_trait("termination") == Some(trait_ref.trait_id) {
            return match *self.cx.interner.kind(ty) {
                bluing_ty::ty::TyKind::Never => true,
                bluing_ty::ty::TyKind::Adt(bluing_ty::ty::AdtId::Enum(id), _) => {
                    let data = &hir.enums[id];
                    data.name.as_str() == "Result"
                        && self.cx.graph[hir.modules[data.module].krate].kind
                            == bluing_hir::CrateKind::Library
                }
                _ => false,
            };
        }
        while let bluing_ty::ty::TyKind::Ref(_, inner, _) = *self.cx.interner.kind(ty) {
            ty = inner;
        }
        matches!(
            self.cx.interner.kind(ty),
            bluing_ty::ty::TyKind::Str
                | bluing_ty::ty::TyKind::Slice(_)
                | bluing_ty::ty::TyKind::FnPtr(_)
        )
    }

    pub(super) fn report_overflow(&mut self, obligation: &Obligation, predicate: Predicate) {
        let message = format!(
            "overflow evaluating the requirement `{}`",
            self.display_predicate(predicate)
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
