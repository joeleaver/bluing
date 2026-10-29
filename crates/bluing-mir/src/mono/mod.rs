//! What code generation compiles, as rustc's analyses before it decide:
//! which items a library exports (`reachable.rs`) and, from them, which
//! function instances are needed. See "Milestone 4, part 4" in DESIGN.md.

pub mod collector;
pub mod instance;
pub mod layouts;
mod mentioned;
pub mod print;
pub mod reachable;
pub mod shim;

use std::collections::BTreeSet;

use bluing_hir::effective_vis::{EffectiveVisibilities, VisDef};
use bluing_hir::hir::Container;
use bluing_hir::{CrateId, DefId, FnId, GenericOwner};
use bluing_ty::TyCx;

use crate::interpret::Evaluator;
pub use mentioned::{const_switch, mono_reachable};
use reachable::{cross_crate_inlinable, requires_monomorphization};

/// What a crate makes available to other crates.
pub struct Reachability {
    pub effective_visibilities: EffectiveVisibilities,
    /// rustc's `reachable_set`.
    pub reachable_set: BTreeSet<VisDef>,
}

impl Reachability {
    /// Computes `krate`'s, once its constants and statics are evaluated.
    pub fn compute(ev: &mut Evaluator<'_, '_>, krate: CrateId) -> Reachability {
        let effective_visibilities = bluing_ty::privacy::effective_visibilities(ev.cx, krate);
        let reachable_set = reachable::reachable_set(ev, krate, &effective_visibilities);
        Reachability {
            effective_visibilities,
            reachable_set,
        }
    }

    /// Whether `def` is a function or static the crate exports compiled
    /// (rustc's `is_reachable_non_generic`): reachable, a free function,
    /// static or impl method, not generic and not compiled by the crates
    /// that use it.
    pub fn is_reachable_non_generic(&self, cx: &TyCx<'_>, def: VisDef) -> bool {
        if !self.reachable_set.contains(&def) {
            return false;
        }
        match def {
            VisDef::Def(DefId::Static(_)) => true,
            VisDef::Def(DefId::Fn(id)) => {
                !matches!(cx.hir.functions[id].container, Container::Trait(_))
                    && !requires_monomorphization(cx, GenericOwner::Fn(id))
                    && !cross_crate_inlinable(cx, def)
            }
            _ => false,
        }
    }

    /// Whether the crate encodes function `id`'s MIR for other crates to
    /// compile, which makes the runtime MIR of its promoted constants
    /// (rustc's `should_encode_mir`): a reachable function that is generic
    /// or `#[inline]`.
    pub fn encodes_mir(&self, cx: &TyCx<'_>, id: FnId) -> bool {
        let def = VisDef::Def(DefId::Fn(id));
        self.reachable_set.contains(&def)
            && (requires_monomorphization(cx, GenericOwner::Fn(id))
                || cross_crate_inlinable(cx, def))
    }
}
