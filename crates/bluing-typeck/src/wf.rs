//! Well-formedness of items: the types in every signature, field and impl
//! header satisfy the bounds of the items they name, fields are sized
//! (except a struct's last), an impl satisfies its trait's supertraits and
//! where clauses, and statics can be shared (no raw pointers) and have
//! values.

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::hir::Fields;
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{GenericOwner, StaticId};
use bluing_ty::fold::{EraseRegions, TyFolder};
use bluing_ty::generics::generics_of;
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{AdtId, GenericArg, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::infer::InferCtxt;
use crate::traits::{Fulfillment, Obligation, Solver, param_env, wf_obligations};

/// Checks every item outside bodies.
pub fn check_items(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[bluing_hir::CrateId]) {
    let hir = cx.hir;
    let checked = |module: bluing_hir::ModuleId| crates.contains(&hir.modules[module].krate);
    for (id, s) in hir.structs.iter().filter(|(_, s)| checked(s.module)) {
        let owner = FieldOwner::Struct(id);
        let tys = cx.items.fields[&owner].clone();
        let ranges = field_ranges(&s.fields);
        let mut wf = Wf::new(cx, consts, GenericOwner::Struct(id), s.loc.file);
        let count = tys.len();
        for (index, (ty, range)) in tys.into_iter().zip(ranges).enumerate() {
            wf.ty(ty, range);
            // Only a struct's last field may be unsized.
            if index + 1 < count {
                wf.lang(ty, "sized", range);
            }
        }
        wf.defaults(GenericOwner::Struct(id));
        wf.finish();
    }
    for (id, e) in hir.enums.iter().filter(|(_, e)| checked(e.module)) {
        let mut wf = Wf::new(cx, consts, GenericOwner::Enum(id), e.loc.file);
        for &variant in &e.variants {
            let owner = FieldOwner::Variant(variant);
            let tys = wf.cx.items.fields[&owner].clone();
            let ranges = field_ranges(&hir.variants[variant].fields);
            for (ty, range) in tys.into_iter().zip(ranges) {
                wf.ty(ty, range);
                wf.lang(ty, "sized", range);
            }
        }
        wf.defaults(GenericOwner::Enum(id));
        wf.finish();
    }
    for (id, t) in hir.traits.iter().filter(|(_, t)| checked(t.module)) {
        let mut wf = Wf::new(cx, consts, GenericOwner::Trait(id), t.loc.file);
        wf.defaults(GenericOwner::Trait(id));
        wf.finish();
    }
    for (id, f) in hir
        .functions
        .iter()
        .filter(|(id, _)| crates.contains(&crate::owner_crate(hir, GenericOwner::Fn(*id))))
    {
        let mut wf = Wf::new(cx, consts, GenericOwner::Fn(id), f.loc.file);
        let sig = wf.cx.items.fn_sigs[id];
        for ty in wf.cx.interner.tys(sig.inputs_and_output).to_vec() {
            wf.ty(ty, f.loc.range);
        }
        wf.where_clauses(GenericOwner::Fn(id));
        wf.defaults(GenericOwner::Fn(id));
        wf.finish();
    }
    for (id, imp) in hir.impls.iter().filter(|(_, imp)| checked(imp.module)) {
        let owner = GenericOwner::Impl(id);
        let mut wf = Wf::new(cx, consts, owner, imp.loc.file);
        let self_ty = wf.cx.impl_self_ty(id);
        wf.ty(self_ty, imp.self_ty.range);
        if let Some(&trait_ref) = wf.cx.impl_trait_refs.get(id) {
            let range = imp
                .trait_ref
                .as_ref()
                .map_or(imp.loc.range, |path| path.range);
            for arg in wf.cx.interner.args(trait_ref.substs).to_vec() {
                if let GenericArg::Ty(ty) = arg {
                    wf.ty(ty, range);
                }
            }
            // The impl must satisfy the trait's where clauses and supertraits.
            let trait_owner = GenericOwner::Trait(trait_ref.trait_id);
            for clause in wf.cx.own_predicates(trait_owner) {
                let required = clause.predicate.subst(wf.cx, trait_ref.substs);
                wf.require(required, range);
            }
        }
        wf.where_clauses(owner);
        wf.defaults(owner);
        wf.finish();
    }
    for (id, c) in hir.consts.iter().filter(|(_, c)| {
        let module = match c.container {
            bluing_hir::hir::Container::Module(module) => module,
            bluing_hir::hir::Container::Trait(t) => hir.traits[t].module,
            bluing_hir::hir::Container::Impl(i) => hir.impls[i].module,
        };
        checked(module)
    }) {
        let owner = match c.container {
            bluing_hir::hir::Container::Module(_) => None,
            bluing_hir::hir::Container::Trait(t) => Some(GenericOwner::Trait(t)),
            bluing_hir::hir::Container::Impl(i) => Some(GenericOwner::Impl(i)),
        };
        let ty = cx.items.const_tys[id];
        let mut wf = match owner {
            Some(owner) => Wf::new(cx, consts, owner, c.loc.file),
            None => {
                let bluing_hir::hir::Container::Module(module) = c.container else {
                    unreachable!("constants without a generic owner are in modules")
                };
                Wf::empty(cx, consts, c.loc.file, module)
            }
        };
        wf.ty(ty, c.ty.range);
        wf.lang(ty, "sized", c.ty.range);
        wf.finish();
    }
    for (id, s) in hir.statics.iter().filter(|(_, s)| checked(s.module)) {
        let ty = cx.items.static_tys[id];
        let mut wf = Wf::empty(cx, consts, s.loc.file, s.module);
        wf.ty(ty, s.ty.range);
        wf.lang(ty, "sized", s.ty.range);
        wf.finish();
        if !s.is_mut {
            check_shareable(cx, id, ty);
        }
        // Nothing could initialize it, nor be read from it (rustc's
        // `uninhabited_static`).
        let mut env = crate::body_env::BodyEnv::for_module(cx, s.module);
        if env
            .layout_of(cx, consts, ty)
            .is_ok_and(|layout| layout.uninhabited)
        {
            cx.diagnostics.push(Diagnostic::lint(
                s.loc.file,
                s.loc.range,
                Lint::UninhabitedStatic,
                "static of uninhabited type",
            ));
        }
    }
}

fn field_ranges(fields: &Fields) -> Vec<TextRange> {
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => {
            fields.iter().map(|field| field.ty.range).collect()
        }
        Fields::Unit => Vec::new(),
    }
}

/// The obligations of one item, proved in its param env.
struct Wf<'c, 'a> {
    cx: &'c mut TyCx<'a>,
    consts: &'c mut dyn ConstEval,
    file: FileId,
    infer: InferCtxt,
    param_env: Vec<Predicate>,
    generics: bluing_ty::generics::Generics,
    fulfillment: Fulfillment,
    crate_id: bluing_hir::CrateId,
}

impl<'c, 'a> Wf<'c, 'a> {
    fn new(
        cx: &'c mut TyCx<'a>,
        consts: &'c mut dyn ConstEval,
        owner: GenericOwner,
        file: FileId,
    ) -> Self {
        let param_env = param_env(cx, owner);
        let generics = generics_of(cx.hir, owner);
        let crate_id = crate::owner_crate(cx.hir, owner);
        Wf {
            cx,
            consts,
            crate_id,
            file,
            infer: InferCtxt::default(),
            param_env,
            generics,
            fulfillment: Fulfillment::default(),
        }
    }

    fn empty(
        cx: &'c mut TyCx<'a>,
        consts: &'c mut dyn ConstEval,
        file: FileId,
        module: bluing_hir::ModuleId,
    ) -> Self {
        let crate_id = cx.hir.modules[module].krate;
        Wf {
            cx,
            consts,
            crate_id,
            file,
            infer: InferCtxt::default(),
            param_env: Vec::new(),
            generics: Default::default(),
            fulfillment: Fulfillment::default(),
        }
    }

    fn require(&mut self, predicate: Predicate, range: TextRange) {
        let predicate = predicate.erase_regions(self.cx);
        self.fulfillment.register(Obligation {
            predicate,
            file: self.file,
            range,
            depth: 0,
        });
    }

    /// `ty` with lifetimes erased and associated types normalized.
    fn normalize(&mut self, ty: Ty, range: TextRange) -> Ty {
        let ty = EraseRegions::new(&mut self.cx.interner).fold_ty(ty);
        let mut solver = Solver {
            cx: self.cx,
            consts: self.consts,
            infer: &mut self.infer,
            param_env: &self.param_env,
            generics: &self.generics,
            crate_id: self.crate_id,
            intercrate: false,
        };
        let (ty, nested) = solver.normalize(ty, 0);
        for predicate in nested {
            self.require(predicate, range);
        }
        ty
    }

    fn ty(&mut self, ty: Ty, range: TextRange) {
        let ty = self.normalize(ty, range);
        for predicate in wf_obligations(self.cx, ty) {
            self.require(predicate, range);
        }
    }

    fn lang(&mut self, ty: Ty, lang: &str, range: TextRange) {
        let ty = self.normalize(ty, range);
        if let Some(predicate) = crate::traits::lang_predicate(self.cx, ty, lang) {
            self.require(predicate, range);
        }
    }

    /// The types in the item's own where clauses must be well-formed too.
    fn where_clauses(&mut self, owner: GenericOwner) {
        for clause in self.cx.own_predicates(owner) {
            let (substs, extra) = match clause.predicate {
                Predicate::Trait(trait_ref) => (trait_ref.substs, None),
                Predicate::Projection(projection) => (projection.alias.substs, Some(projection.ty)),
            };
            let tys: Vec<Ty> = self
                .cx
                .interner
                .args(substs)
                .iter()
                .filter_map(|arg| match arg {
                    GenericArg::Ty(ty) => Some(*ty),
                    _ => None,
                })
                .chain(extra)
                .collect();
            for ty in tys {
                self.ty(ty, clause.range);
            }
        }
    }

    /// Defaults that mention no other parameter must satisfy the bounds
    /// that only mention parameters with such defaults.
    fn defaults(&mut self, owner: GenericOwner) {
        let identity = self.cx.identity_substs(owner);
        let mut args: Vec<GenericArg> = self.cx.interner.args(identity).to_vec();
        let mut defaulted = vec![false; args.len()];
        let own_start = self.generics.own_start as usize;
        for local in 0..self.generics.own().len() {
            let id = bluing_hir::GenericParamId {
                owner,
                index: local as u32,
            };
            let Some(&default) = self.cx.items.param_defaults.get(&id) else {
                continue;
            };
            let mentions_params = match default {
                GenericArg::Ty(ty) => !params_in(self.cx, ty).is_empty(),
                GenericArg::Const(bluing_ty::ty::Const::Param(_)) => true,
                _ => false,
            };
            if !mentions_params {
                args[own_start + local] = default;
                defaulted[own_start + local] = true;
            }
        }
        if !defaulted.contains(&true) {
            return;
        }
        let substs = self.cx.interner.substs(args);
        for clause in self.cx.own_predicates(owner) {
            let Predicate::Trait(trait_ref) = clause.predicate else {
                continue;
            };
            let mut mentioned = Vec::new();
            for arg in self.cx.interner.args(trait_ref.substs).to_vec() {
                if let GenericArg::Ty(ty) = arg {
                    mentioned.extend(params_in(self.cx, ty));
                }
            }
            if mentioned.is_empty() || !mentioned.iter().all(|&index| defaulted[index as usize]) {
                continue;
            }
            let required = clause.predicate.subst(self.cx, substs);
            self.require(required, clause.range);
        }
    }

    fn finish(mut self) {
        let mut solver = Solver {
            cx: self.cx,
            consts: self.consts,
            infer: &mut self.infer,
            param_env: &self.param_env,
            generics: &self.generics,
            crate_id: self.crate_id,
            intercrate: false,
        };
        self.fulfillment.select_where_possible(&mut solver);
    }
}

/// A non-`mut` static is shared by all code, so its type must be safe to
/// share: Rust requires `Sync`, which every type Bluing has so far is
/// unless it contains a raw pointer.
fn check_shareable(cx: &mut TyCx<'_>, id: StaticId, ty: Ty) {
    let mut visiting = Vec::new();
    if let Some(culprit) = unshareable_part(cx, ty, &mut visiting) {
        let s = &cx.hir.statics[id];
        let message = format!(
            "`{}` cannot be shared between threads safely, so it cannot be the type of a static",
            cx.display(culprit, None)
        );
        cx.diagnostics.push(Diagnostic::new(
            s.loc.file,
            s.ty.range,
            Code::TraitBound,
            message,
        ));
    }
}

/// The raw pointer type inside `ty` that keeps it from being shared, if any.
fn unshareable_part(cx: &mut TyCx<'_>, ty: Ty, visiting: &mut Vec<Ty>) -> Option<Ty> {
    if visiting.contains(&ty) {
        return None;
    }
    visiting.push(ty);
    let kind = cx.interner.kind(ty).clone();
    let found = match kind {
        TyKind::RawPtr(..) => Some(ty),
        TyKind::Ref(_, inner, _) | TyKind::Array(inner, _) | TyKind::Slice(inner) => {
            unshareable_part(cx, inner, visiting)
        }
        TyKind::Tuple(list) => {
            let tys = cx.interner.tys(list).to_vec();
            tys.into_iter()
                .find_map(|ty| unshareable_part(cx, ty, visiting))
        }
        TyKind::Adt(adt, substs) => {
            let owners: Vec<FieldOwner> = match adt {
                AdtId::Struct(id) => vec![FieldOwner::Struct(id)],
                AdtId::Enum(id) => cx.hir.enums[id]
                    .variants
                    .iter()
                    .map(|&variant| FieldOwner::Variant(variant))
                    .collect(),
            };
            owners.into_iter().find_map(|owner| {
                let fields = cx.items.fields[&owner].clone();
                fields.into_iter().find_map(|field| {
                    let field = bluing_ty::fold::subst(&mut cx.interner, field, substs);
                    unshareable_part(cx, field, visiting)
                })
            })
        }
        _ => None,
    };
    visiting.pop();
    found
}

/// The indexes of the type parameters `ty` mentions.
fn params_in(cx: &TyCx<'_>, ty: Ty) -> Vec<u32> {
    let mut params = Vec::new();
    crate::infer::visit(&cx.interner, ty, &mut |kind| {
        if let TyKind::Param(index) = kind {
            params.push(index.0);
        }
    });
    params
}
