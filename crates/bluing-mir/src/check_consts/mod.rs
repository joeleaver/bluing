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

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::body::BodyOwner;
use bluing_hir::{ConstId, Hir};
use bluing_ty::TyCx;
use bluing_typeck::BodyEnv;

pub use escaping::check_escaping_mut_borrows;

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
        BodyOwner::Const(_) => Some(ConstContext::Const),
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
/// their MIR as other bodies need them, and the errors const checking
/// finds in those bodies (rustc's `mir_const_qualif`).
pub struct QualifCx<'a> {
    /// The MIR of every body, before promotion (as rustc computes qualifs
    /// on built MIR).
    bodies: &'a BTreeMap<BodyOwner, Body>,
    /// Each body's qualifs; `None` while they are being computed.
    qualifs: FxHashMap<BodyOwner, Option<ConstQualifs>>,
    pub diagnostics: Vec<Diagnostic>,
    /// The bodies with errors const checking reported, or whose qualifs
    /// could not be computed (a cycle): they are not evaluated, as rustc's
    /// tainted bodies.
    pub tainted: BTreeSet<BodyOwner>,
}

impl<'a> QualifCx<'a> {
    pub fn new(bodies: &'a BTreeMap<BodyOwner, Body>) -> Self {
        QualifCx {
            bodies,
            qualifs: FxHashMap::default(),
            diagnostics: Vec::new(),
            tainted: BTreeSet::new(),
        }
    }

    /// Const checks `owner`'s body (that of a constant context), once:
    /// reports its errors, and gives the qualifs of what it returns
    /// (nothing for a body that has none, having had errors).
    pub fn body_qualifs(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> ConstQualifs {
        match self.qualifs.get(&owner) {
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
                self.tainted.insert(owner);
                return ConstQualifs::default();
            }
            None => {}
        }
        let bodies = self.bodies;
        let Some(body) = bodies.get(&owner) else {
            return ConstQualifs::default();
        };
        self.qualifs.insert(owner, None);
        let errors = check_escaping_mut_borrows(cx, body);
        if !errors.is_empty() {
            self.diagnostics.extend(errors);
            self.tainted.insert(owner);
        }
        let mut env = BodyEnv::new(cx, owner);
        let const_kind = const_context(cx.hir, owner);
        let mut ccx = ConstCx {
            cx,
            qcx: self,
            env: &mut env,
            body,
            const_kind,
        };
        let qualifs = resolver::qualifs_in_return_place(&mut ccx);
        self.qualifs.insert(owner, Some(qualifs));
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
    };
    (loc.file, loc.range)
}

/// The name of `owner`.
pub fn owner_name(cx: &TyCx<'_>, owner: BodyOwner) -> String {
    let hir = cx.hir;
    match owner {
        BodyOwner::Fn(id) => hir.functions[id].name.to_string(),
        BodyOwner::Const(id) => hir.consts[id]
            .name
            .as_ref()
            .map_or("_".to_owned(), ToString::to_string),
        BodyOwner::Static(id) => hir.statics[id].name.to_string(),
    }
}

/// A body being checked, in its environment (rustc's `ConstCx`).
pub struct ConstCx<'c, 'a, 'cx> {
    pub cx: &'c mut TyCx<'cx>,
    pub qcx: &'c mut QualifCx<'a>,
    pub env: &'c mut BodyEnv,
    pub body: &'c Body,
    pub const_kind: Option<ConstContext>,
}
