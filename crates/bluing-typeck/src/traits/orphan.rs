//! The orphan rules (RFC 2451): which crate may implement a trait for a
//! type. They decide which impls a crate may write, and in coherence which
//! trait references are knowable: those no other crate could implement.

use bluing_hir::CrateId;
use bluing_ty::TraitRef;
use bluing_ty::ty::{AdtId, GenericArg, InferTy, Ty, TyKind};

use super::Solver;

/// Whose point of view the rules are applied from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum InCrate {
    Local(CrateId),
    /// Some crate downstream of the current one, whose types could be any
    /// of the types not known yet.
    Remote,
}

pub enum OrphanError {
    /// No type in the trait reference is local.
    NonLocalInputType,
    /// A type parameter appears, not covered by a local type, before the
    /// first local type.
    UncoveredTy(Ty),
}

impl Solver<'_, '_> {
    /// Whether the crate `in_crate` may implement `trait_ref`, as far as its
    /// types go: some type in it, in order, is local (through `&` and
    /// `&mut`), with no uncovered type parameter before it.
    pub fn orphan_check(
        &mut self,
        trait_ref: TraitRef,
        in_crate: InCrate,
    ) -> Result<(), OrphanError> {
        let args: Vec<GenericArg> = self.cx.interner.args(trait_ref.substs).to_vec();
        for arg in args {
            let GenericArg::Ty(ty) = arg else {
                continue;
            };
            let inner = self.uncover_fundamental(ty);
            if self.is_local(inner, in_crate) {
                return Ok(());
            }
            if in_crate != InCrate::Remote
                && matches!(self.cx.interner.kind(inner), TyKind::Param(_))
            {
                return Err(OrphanError::UncoveredTy(inner));
            }
        }
        Err(OrphanError::NonLocalInputType)
    }

    /// Whether every impl that could prove `trait_ref` is known: no crate
    /// downstream could implement it, and the trait is local or the current
    /// crate is the one that may implement it.
    pub(super) fn is_knowable(&mut self, trait_ref: TraitRef) -> bool {
        let trait_ref = TraitRef {
            trait_id: trait_ref.trait_id,
            substs: self.resolve_substs(trait_ref.substs),
        };
        if self.orphan_check(trait_ref, InCrate::Remote).is_ok() {
            return false;
        }
        let current = self.current_crate();
        let trait_crate = self.cx.hir.modules[self.cx.hir.traits[trait_ref.trait_id].module].krate;
        trait_crate == current
            || self
                .orphan_check(trait_ref, InCrate::Local(current))
                .is_ok()
    }

    fn uncover_fundamental(&mut self, ty: Ty) -> Ty {
        let ty = self.infer.shallow_resolve(&mut self.cx.interner, ty);
        match *self.cx.interner.kind(ty) {
            TyKind::Ref(_, inner, _) => self.uncover_fundamental(inner),
            _ => ty,
        }
    }

    fn is_local(&self, ty: Ty, in_crate: InCrate) -> bool {
        match (self.cx.interner.kind(ty), in_crate) {
            (&TyKind::Adt(adt, _), InCrate::Local(krate)) => {
                let module = match adt {
                    AdtId::Struct(id) => self.cx.hir.structs[id].module,
                    AdtId::Enum(id) => self.cx.hir.enums[id].module,
                };
                self.cx.hir.modules[module].krate == krate
            }
            (TyKind::Param(_) | TyKind::Infer(InferTy::Ty(_)), InCrate::Remote) => true,
            _ => false,
        }
    }

    fn current_crate(&self) -> CrateId {
        self.crate_id
    }
}
