//! Types, generics and item signatures of the Bluing compiler.
//!
//! [`collect`] lowers the types in every item's signature, checking what
//! needs types to check: lifetime elision, generic arguments, where `_` and
//! `!` may appear, unused parameters, and impl headers.

mod anon_const;
mod args;
mod assoc_ty;
pub mod binder;
mod coherence;
mod collect;
mod discriminants;
mod display;
mod elaborate;
pub mod fold;
pub mod generics;
pub mod layout;
pub mod lower;
mod params;
pub mod predicates;
pub mod privacy;
pub mod ty;
pub mod variance;
pub mod walk;

pub use anon_const::ConstEval;
pub use coherence::{SimplifiedType, TraitRef};
pub use collect::ItemTypes;
pub use discriminants::{VariantDiscr, checked_add, wrap_incr};
pub use display::TyDisplay;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use bluing_base::Diagnostic;
use bluing_hir::body::{AnonConsts, Body, BodyOwner};
use bluing_hir::{
    Analysis, AnonConstId, CrateGraph, Files, GenericParamId, Hir, ImplId, Resolutions, TypeAliasId,
};
use la_arena::ArenaMap;

use crate::generics::Generics;
use crate::ty::{Interner, Ty};

/// The types of a compilation: the interner, every item's signature, and the
/// index of inherent impls.
pub struct TyCx<'a> {
    pub hir: &'a Hir,
    pub bodies: &'a BTreeMap<BodyOwner, Body>,
    pub anon_consts: &'a AnonConsts,
    /// The type of each anonymous constant whose type was decided, by
    /// lowering the type or expression it is in (rustc's
    /// `feed_anon_const_type`).
    pub anon_const_tys: HashMap<AnonConstId, Ty>,
    /// The value of each anonymous constant that is a literal of its type
    /// (maybe negated or in braces), which lowering it found.
    pub anon_const_literals: HashMap<AnonConstId, u128>,
    pub graph: &'a CrateGraph,
    pub files: &'a Files,
    pub resolutions: &'a Resolutions,
    pub interner: Interner,
    pub items: ItemTypes,
    pub impl_trait_refs: ArenaMap<ImplId, TraitRef>,
    pub inherent_impls: BTreeMap<SimplifiedType, Vec<ImplId>>,
    /// The impls of each trait.
    pub trait_impls: BTreeMap<bluing_hir::TraitId, Vec<ImplId>>,
    alias_state: ArenaMap<TypeAliasId, collect::AliasState>,
    predicates_in_progress: std::collections::BTreeSet<bluing_hir::GenericOwner>,
    param_bounds: BTreeMap<GenericParamId, Vec<TraitRef>>,
    param_bounds_in_progress: std::collections::BTreeSet<GenericParamId>,
    impl_trait_refs_lowered: std::collections::BTreeSet<ImplId>,
    default_state: BTreeMap<GenericParamId, collect::Lazy<ty::GenericArg>>,
    /// The variances of every struct, enum and function, once asked for.
    variances: Option<BTreeMap<bluing_hir::GenericOwner, Vec<variance::Variance>>>,
    /// The layouts of types without parameters, once asked for.
    pub layouts: HashMap<Ty, Result<Rc<layout::Layout>, layout::LayoutError>>,
    /// Diagnostics reported so far.
    pub diagnostics: Vec<Diagnostic>,
}

/// Lowers every item's signature.
pub fn collect<'a>(analysis: &'a Analysis, graph: &'a CrateGraph) -> TyCx<'a> {
    let mut cx = TyCx {
        hir: &analysis.hir,
        bodies: &analysis.bodies,
        anon_consts: &analysis.anon_consts,
        anon_const_tys: HashMap::new(),
        anon_const_literals: HashMap::new(),
        graph,
        files: &analysis.files,
        resolutions: &analysis.resolutions,
        interner: Interner::default(),
        items: ItemTypes::default(),
        impl_trait_refs: ArenaMap::default(),
        inherent_impls: BTreeMap::new(),
        trait_impls: BTreeMap::new(),
        alias_state: ArenaMap::default(),
        predicates_in_progress: Default::default(),
        param_bounds: BTreeMap::new(),
        param_bounds_in_progress: Default::default(),
        impl_trait_refs_lowered: Default::default(),
        default_state: BTreeMap::new(),
        layouts: HashMap::new(),
        variances: None,
        diagnostics: Vec::new(),
    };
    cx.collect_items();
    cx.check_impls();
    cx
}

impl TyCx<'_> {
    /// `ty` printed for a diagnostic, naming parameters from `generics`.
    pub fn display(&self, ty: Ty, generics: Option<&Generics>) -> String {
        TyDisplay {
            interner: &self.interner,
            hir: self.hir,
            files: self.files,
            anon_consts: self.anon_consts,
            generics,
            ty,
        }
        .to_string()
    }
}
