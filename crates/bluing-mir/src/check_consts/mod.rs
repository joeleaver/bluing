//! What rustc's const checking (`check_consts`) finds on MIR, and what
//! promotion asks of it: errors in constant contexts (E0764, in
//! `escaping`), and the qualifs of a value (`qualifs`), which for a
//! constant item's value come from a dataflow analysis of its body
//! (`resolver`, rustc's `mir_const_qualif`). As in rustc, every body of a
//! constant context has its value's qualifs computed before it is
//! promoted, which is where a cycle between constants is found.

mod escaping;
pub mod qualifs;
mod resolver;

use std::collections::BTreeSet;

use rustc_hash::FxHashMap;

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::body::BodyOwner;
use bluing_hir::hir::Fields;
use bluing_hir::resolve::{ScopeOrigin, SigScope};
use bluing_hir::{AnonConstId, ConstId, Hir};
use bluing_ty::TyCx;
use bluing_typeck::BodyEnv;

pub use escaping::check_escaping_mut_borrows;

use crate::Queries;
use crate::mir::Body;

/// The constant context a body is (rustc's `ConstContext`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstContext {
    Const,
    Static,
    ConstFn,
}

/// The constant context of `owner`'s body, if it is one.
pub fn const_context(hir: &Hir, owner: BodyOwner) -> Option<ConstContext> {
    match owner {
        BodyOwner::Const(_) | BodyOwner::AnonConst(_) => Some(ConstContext::Const),
        BodyOwner::Static(_) => Some(ConstContext::Static),
        BodyOwner::Fn(id) if hir.functions[id].is_const => Some(ConstContext::ConstFn),
        BodyOwner::Fn(_) => None,
    }
}

/// What a value may hold that promotion cannot have in memory shared for
/// the whole program (rustc's `ConstQualifs`): interior mutability, or
/// something to drop.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstQualifs {
    pub has_mut_interior: bool,
    pub needs_drop: bool,
}

/// The qualifs of the values of constant contexts' bodies, computed from
/// their MIR as other bodies need them, and the bodies const checking
/// found errors in (rustc's `mir_const_qualif`).
#[derive(Default)]
pub struct QualifState {
    /// Each body's qualifs; `None` while they are being computed.
    qualifs: FxHashMap<BodyOwner, Option<ConstQualifs>>,
    /// The bodies with errors const checking reported, or whose qualifs
    /// could not be computed (a cycle): they are not evaluated, as rustc's
    /// tainted bodies.
    pub tainted: BTreeSet<BodyOwner>,
}

impl Queries {
    /// Const checks `owner`'s body (that of a constant context), once:
    /// reports its errors, and gives the qualifs of what it returns
    /// (nothing for a body that has none, having had errors).
    pub fn body_qualifs(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> ConstQualifs {
        match self.qualifs.qualifs.get(&owner) {
            Some(Some(qualifs)) => return *qualifs,
            Some(None) => {
                let (file, range) = owner_loc(cx, owner);
                let name = owner_name(cx, owner);
                let cycle = Diagnostic::new(
                    file,
                    range,
                    Code::Cycle,
                    format!("cycle detected when const checking `{name}`"),
                );
                // The body in the cycle may ask more than once; rustc
                // reports the same error once.
                if !self.diagnostics.contains(&cycle) {
                    self.diagnostics.push(cycle);
                }
                self.qualifs.tainted.insert(owner);
                return ConstQualifs::default();
            }
            None => {}
        }
        let Ok(body) = self.mir_built(cx, owner) else {
            return ConstQualifs::default();
        };
        self.qualifs.qualifs.insert(owner, None);
        let errors = check_escaping_mut_borrows(cx, &body);
        if !errors.is_empty() {
            self.diagnostics.extend(errors);
            self.qualifs.tainted.insert(owner);
        }
        let mut env = BodyEnv::new(cx, owner);
        let const_kind = const_context(cx.hir, owner);
        let mut ccx = ConstCx {
            cx,
            q: self,
            env: &mut env,
            body: &body,
            const_kind,
        };
        let qualifs = resolver::qualifs_in_return_place(&mut ccx);
        self.qualifs.qualifs.insert(owner, Some(qualifs));
        qualifs
    }

    /// The qualifs of constant item `id`'s value (rustc's
    /// `mir_const_qualif`).
    pub fn const_qualifs(&mut self, cx: &mut TyCx<'_>, id: ConstId) -> ConstQualifs {
        self.body_qualifs(cx, BodyOwner::Const(id))
    }
}

/// Where `owner` is defined.
pub fn owner_loc(cx: &TyCx<'_>, owner: BodyOwner) -> (FileId, TextRange) {
    let hir = cx.hir;
    let loc = match owner {
        BodyOwner::Fn(id) => hir.functions[id].loc,
        BodyOwner::Const(id) => hir.consts[id].loc,
        BodyOwner::Static(id) => hir.statics[id].loc,
        BodyOwner::AnonConst(id) => {
            let c = &cx.anon_consts[id];
            return (c.file, c.range);
        }
    };
    (loc.file, loc.range)
}

/// Where the code of MIR of `owner` is: its item's, or a constructor's
/// struct or variant.
pub fn mir_owner_loc(cx: &TyCx<'_>, owner: crate::mir::MirOwner) -> (FileId, TextRange) {
    let hir = cx.hir;
    let loc = match owner {
        crate::mir::MirOwner::Body(owner) => return owner_loc(cx, owner),
        crate::mir::MirOwner::Ctor(bluing_ty::ty::CallableId::StructCtor(id)) => {
            hir.structs[id].loc
        }
        crate::mir::MirOwner::Ctor(bluing_ty::ty::CallableId::VariantCtor(id)) => {
            hir.variants[id].loc
        }
        crate::mir::MirOwner::Ctor(bluing_ty::ty::CallableId::Fn(_)) => {
            unreachable!("a function is no constructor")
        }
    };
    (loc.file, loc.range)
}

/// The name of `owner`; an anonymous constant is named after the item it
/// is in, as rustc names it: `f::{constant#0}`.
pub fn owner_name(cx: &TyCx<'_>, owner: BodyOwner) -> String {
    let hir = cx.hir;
    match owner {
        BodyOwner::Fn(id) => hir.functions[id].name.to_string(),
        BodyOwner::Const(id) => hir.consts[id]
            .name
            .as_ref()
            .map_or("_".to_owned(), ToString::to_string),
        BodyOwner::Static(id) => hir.statics[id].name.to_string(),
        BodyOwner::AnonConst(id) => {
            let parent = anon_parent(cx, id);
            // Numbered among the anonymous constants of the same definition,
            // in the order they are written (signature first, as rustc's).
            let index = cx
                .anon_consts
                .iter()
                .take_while(|&(other, _)| other != id)
                .filter(|&(other, _)| anon_parent(cx, other) == parent)
                .count();
            let parent = match parent {
                (ScopeOrigin::Body(owner), _) => owner_name(cx, owner),
                (ScopeOrigin::Signature(owner), field) => {
                    let mut name = signature_name(hir, owner);
                    if let Some(field) = field {
                        name = format!("{name}::{field}");
                    }
                    name
                }
                (ScopeOrigin::Module, _) => unreachable!("anonymous constants are in items"),
            };
            format!("{parent}::{{constant#{index}}}")
        }
    }
}

/// The definition anonymous constant `id` is in, as rustc's definition
/// paths have it: a function's, constant's or static's signature and body
/// are one, one in the type of a field is the field's (`S::a`, or
/// `E::V::0` for an enum's variant), and a discriminant is its variant's
/// (`E::V`).
fn anon_parent(cx: &TyCx<'_>, id: AnonConstId) -> (ScopeOrigin, Option<String>) {
    let hir = cx.hir;
    let c = &cx.anon_consts[id];
    let in_field = |fields: &Fields| match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields
            .iter()
            .find(|field| field.ty.range.contains_range(c.range))
            .map(|field| field.name.to_string()),
        Fields::Unit => None,
    };
    let field = match def_parent(c.parent) {
        ScopeOrigin::Signature(SigScope::Struct(s)) => in_field(&hir.structs[s].fields),
        ScopeOrigin::Signature(SigScope::Enum(e)) => {
            hir.enums[e].variants.iter().find_map(|&variant| {
                let variant = &hir.variants[variant];
                // A discriminant is the variant's.
                let discriminant = (variant.discriminant.as_ref())
                    .map(|expr| expr.value.syntax_node_ptr().text_range());
                if discriminant == Some(c.range) {
                    return Some(variant.name.to_string());
                }
                let field = in_field(&variant.fields)?;
                Some(format!("{}::{field}", variant.name))
            })
        }
        _ => None,
    };
    (def_parent(c.parent), field)
}

/// The definition an anonymous constant in `origin` belongs to: a
/// function's, constant's or static's signature and body are one.
fn def_parent(origin: ScopeOrigin) -> ScopeOrigin {
    match origin {
        ScopeOrigin::Signature(SigScope::Fn(id)) => ScopeOrigin::Body(BodyOwner::Fn(id)),
        ScopeOrigin::Signature(SigScope::Const(id)) => ScopeOrigin::Body(BodyOwner::Const(id)),
        ScopeOrigin::Signature(SigScope::Static(id)) => ScopeOrigin::Body(BodyOwner::Static(id)),
        ScopeOrigin::Signature(SigScope::ImplSelfTy(id)) => {
            ScopeOrigin::Signature(SigScope::Impl(id))
        }
        origin => origin,
    }
}

fn signature_name(hir: &Hir, owner: SigScope) -> String {
    match owner {
        SigScope::Struct(id) => hir.structs[id].name.to_string(),
        SigScope::Enum(id) => hir.enums[id].name.to_string(),
        SigScope::Trait(id) => hir.traits[id].name.to_string(),
        SigScope::Impl(_) | SigScope::ImplSelfTy(_) => "{impl}".to_owned(),
        SigScope::Fn(id) => hir.functions[id].name.to_string(),
        SigScope::TypeAlias(id) => hir.type_aliases[id].name.to_string(),
        SigScope::Const(id) => hir.consts[id]
            .name
            .as_ref()
            .map_or("_".to_owned(), ToString::to_string),
        SigScope::Static(id) => hir.statics[id].name.to_string(),
    }
}

/// A body being checked, in its environment (rustc's `ConstCx`).
pub struct ConstCx<'c, 'cx> {
    pub cx: &'c mut TyCx<'cx>,
    pub q: &'c mut Queries,
    pub env: &'c mut BodyEnv,
    pub body: &'c Body,
    pub const_kind: Option<ConstContext>,
}
