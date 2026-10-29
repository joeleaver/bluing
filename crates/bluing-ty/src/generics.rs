//! The generic parameters of each item, numbered the way types refer to them:
//! the parent item's parameters first (the impl or trait of a method), then a
//! trait's implicit `Self`, then the item's own.

use bluing_hir::hir::{Container, GenericParamKind, GenericParams};
use bluing_hir::{FnId, GenericOwner, GenericParamId, Hir, Name};

use crate::ty::ParamIndex;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamKind {
    Lifetime,
    Type { has_default: bool },
    Const { has_default: bool },
}

#[derive(Clone, Debug)]
pub struct ParamDef {
    pub name: Name,
    pub kind: ParamKind,
    /// The parameter in the HIR: its owner's, and its index there. A
    /// trait's implicit `Self` has none.
    pub id: Option<GenericParamId>,
}

/// The generic parameters in scope for an item.
#[derive(Clone, Debug, Default)]
pub struct Generics {
    /// Every parameter in index order: the parent's, `Self`, the item's own.
    pub params: Vec<ParamDef>,
    /// Where the item's own parameters start.
    pub own_start: u32,
}

impl Generics {
    pub fn own(&self) -> &[ParamDef] {
        &self.params[self.own_start as usize..]
    }

    pub fn name(&self, index: ParamIndex) -> Option<&Name> {
        self.params.get(index.0 as usize).map(|param| &param.name)
    }
}

/// The parent of an item's generics, if it has one.
pub fn parent(hir: &Hir, owner: GenericOwner) -> Option<GenericOwner> {
    let container = match owner {
        GenericOwner::Fn(id) => hir.functions[id].container,
        GenericOwner::TypeAlias(id) => hir.type_aliases[id].container,
        GenericOwner::Struct(_)
        | GenericOwner::Enum(_)
        | GenericOwner::Trait(_)
        | GenericOwner::Impl(_) => {
            return None;
        }
    };
    match container {
        Container::Module(_) => None,
        Container::Trait(id) => Some(GenericOwner::Trait(id)),
        Container::Impl(id) => Some(GenericOwner::Impl(id)),
    }
}

/// The item's own parameter list in the HIR.
pub fn hir_params(hir: &Hir, owner: GenericOwner) -> &GenericParams {
    match owner {
        GenericOwner::Struct(id) => &hir.structs[id].generics,
        GenericOwner::Enum(id) => &hir.enums[id].generics,
        GenericOwner::Fn(id) => &hir.functions[id].generics,
        GenericOwner::Trait(id) => &hir.traits[id].generics,
        GenericOwner::Impl(id) => &hir.impls[id].generics,
        GenericOwner::TypeAlias(id) => &hir.type_aliases[id].generics,
    }
}

pub fn generics_of(hir: &Hir, owner: GenericOwner) -> Generics {
    let mut params = match parent(hir, owner) {
        Some(parent) => generics_of(hir, parent).params,
        None => Vec::new(),
    };
    if matches!(owner, GenericOwner::Trait(_)) {
        params.push(ParamDef {
            name: Name::new("Self"),
            kind: ParamKind::Type { has_default: false },
            id: None,
        });
    }
    let own_start = params.len() as u32;
    // A function's late-bound lifetimes are bound by its signature instead
    // (rustc's `generics_of` leaves them out).
    let own = (hir_params(hir, owner).params.iter().enumerate())
        .map(|(index, param)| {
            let id = GenericParamId {
                owner,
                index: index as u32,
            };
            (id, param)
        })
        .filter(|(id, _)| !hir.late_bound.contains(id));
    params.extend(own.map(|(id, param)| ParamDef {
        id: Some(id),
        name: param.name.clone(),
        kind: match &param.kind {
            GenericParamKind::Lifetime { .. } => ParamKind::Lifetime,
            GenericParamKind::Type { default, .. } => ParamKind::Type {
                has_default: default.is_some(),
            },
            GenericParamKind::Const { default, .. } => ParamKind::Const {
                has_default: default.is_some(),
            },
        },
    }));
    Generics { params, own_start }
}

/// The index of a parameter among all the parameters in scope of its
/// owner. A late-bound lifetime has none: see [`late_bound_var`].
pub fn param_index(hir: &Hir, id: GenericParamId) -> ParamIndex {
    early_param_index(hir, id).expect("a generic parameter, not a late-bound lifetime")
}

/// The index of a parameter among all the parameters in scope of its
/// owner, unless it is a late-bound lifetime.
pub fn early_param_index(hir: &Hir, id: GenericParamId) -> Option<ParamIndex> {
    let generics = generics_of(hir, id.owner);
    let local = generics
        .own()
        .iter()
        .position(|param| param.id == Some(id))?;
    Some(ParamIndex(generics.own_start + local as u32))
}

/// The late-bound lifetimes of a function, in order: the variables its
/// signature binds before its elided lifetimes.
pub fn late_bound_lifetimes(hir: &Hir, id: FnId) -> Vec<GenericParamId> {
    let owner = GenericOwner::Fn(id);
    (0..hir.functions[id].generics.params.len() as u32)
        .map(|index| GenericParamId { owner, index })
        .filter(|id| hir.late_bound.contains(id))
        .collect()
}

/// The variable a function's signature binds for its late-bound lifetime
/// `id`.
pub fn late_bound_var(hir: &Hir, id: GenericParamId) -> Option<u32> {
    let GenericOwner::Fn(fn_id) = id.owner else {
        return None;
    };
    let position = late_bound_lifetimes(hir, fn_id)
        .iter()
        .position(|&p| p == id)?;
    Some(position as u32)
}
