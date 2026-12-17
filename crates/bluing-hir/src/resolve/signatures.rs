//! Resolves every signature: walks each item with the lexical scope (generic
//! parameters and `Self`) its paths are written in.

use super::types::{LexScope, ScopeOrigin, TypeResolver};
use super::{NameEnv, Resolver, SelfTyOf};
use crate::body::AnonConstKind;
use crate::hir::{Container, Fields, GenericParams, Hir, SelfParamKind};
use crate::{
    ConstId, EnumId, FileId, FnId, GenericOwner, ImplId, ModuleId, StaticId, StructId, TraitId,
    TypeAliasId,
};

impl Resolver<'_> {
    pub(super) fn resolve_signatures(&mut self) {
        let hir = self.hir;
        let env = NameEnv {
            hir,
            graph: self.graph,
            crate_roots: &self.out.crate_roots,
            scopes: &self.out.scopes,
            preludes: &self.out.preludes,
            def_visibilities: &self.out.def_visibilities,
            progress: None,
        };
        let mut types = TypeResolver {
            env: &env,
            diagnostics: &mut self.diagnostics,
            paths: &mut self.out.paths,
            lifetimes: &mut self.out.lifetimes,
            anon_consts: &mut self.out.anon_const_sources,
            locals: None,
        };
        types.resolve_items();
    }
}

impl TypeResolver<'_, '_> {
    /// Resolves the signature of every item.
    fn resolve_items(&mut self) {
        let hir = self.env.hir;
        for (id, s) in hir.structs.iter() {
            let scope = sig_scope(hir, SigScope::Struct(id));
            self.resolve_generics(&scope, &s.generics);
            self.resolve_fields(&scope, &s.fields);
        }
        for (id, e) in hir.enums.iter() {
            let scope = sig_scope(hir, SigScope::Enum(id));
            self.resolve_generics(&scope, &e.generics);
            for &variant in &e.variants {
                let variant = &hir.variants[variant];
                self.resolve_fields(&scope, &variant.fields);
                if let Some(discriminant) = &variant.discriminant {
                    self.anon_const(&scope, discriminant, AnonConstKind::Discriminant);
                }
            }
        }
        for (id, t) in hir.traits.iter() {
            let scope = sig_scope(hir, SigScope::Trait(id));
            self.resolve_generics(&scope, &t.generics);
            for bound in &t.supertraits {
                self.resolve_bound(&scope, bound);
            }
        }
        for (id, imp) in hir.impls.iter() {
            let scope = sig_scope(hir, SigScope::Impl(id));
            self.resolve_generics(&scope, &imp.generics);
            if let Some(trait_ref) = &imp.trait_ref {
                self.resolve_trait_ref(&scope, trait_ref);
            }
            let scope = sig_scope(hir, SigScope::ImplSelfTy(id));
            self.resolve_type(&scope, &imp.self_ty);
        }
        for (id, f) in hir.functions.iter() {
            let scope = sig_scope(hir, SigScope::Fn(id));
            self.resolve_generics(&scope, &f.generics);
            if let Some(self_param) = &f.self_param {
                match &self_param.kind {
                    SelfParamKind::Value { .. } => {}
                    SelfParamKind::Ref { lifetime, .. } => {
                        if let Some(lifetime) = lifetime {
                            self.resolve_lifetime(&scope, lifetime);
                        }
                    }
                    SelfParamKind::Typed { ty, .. } => self.resolve_type(&scope, ty),
                }
            }
            for param in &f.params {
                self.resolve_type(&scope, &param.ty);
            }
            if let Some(ret) = &f.ret {
                self.resolve_type(&scope, ret);
            }
        }
        for (id, alias) in hir.type_aliases.iter() {
            let scope = sig_scope(hir, SigScope::TypeAlias(id));
            self.resolve_generics(&scope, &alias.generics);
            for bound in &alias.bounds {
                self.resolve_bound(&scope, bound);
            }
            if let Some(ty) = &alias.ty {
                self.resolve_type(&scope, ty);
            }
        }
        for (id, c) in hir.consts.iter() {
            let scope = sig_scope(hir, SigScope::Const(id));
            self.resolve_type(&scope, &c.ty);
        }
        for (id, s) in hir.statics.iter() {
            let scope = sig_scope(hir, SigScope::Static(id));
            self.resolve_type(&scope, &s.ty);
        }
    }

    fn resolve_fields(&mut self, scope: &LexScope<'_>, fields: &Fields) {
        if let Fields::Record(fields) | Fields::Tuple(fields) = fields {
            for field in fields {
                self.resolve_type(scope, &field.ty);
            }
        }
    }
}

/// The item whose signature a path is written in, which decides the
/// scope it is resolved in (and that of the anonymous constants in it).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SigScope {
    Struct(StructId),
    Enum(EnumId),
    Trait(TraitId),
    /// An impl's generic parameters and trait.
    Impl(ImplId),
    /// An impl's self type, where `Self` is not allowed.
    ImplSelfTy(ImplId),
    Fn(FnId),
    TypeAlias(TypeAliasId),
    Const(ConstId),
    Static(StaticId),
}

/// The scope of the paths in `owner`'s signature.
pub(crate) fn sig_scope(hir: &Hir, owner: SigScope) -> LexScope<'_> {
    let mut lex = match owner {
        SigScope::Struct(id) => {
            let s = &hir.structs[id];
            scope(
                s.module,
                s.loc.file,
                vec![(GenericOwner::Struct(id), &s.generics)],
                Some(SelfTyOf::Struct(id)),
            )
        }
        SigScope::Enum(id) => {
            let e = &hir.enums[id];
            scope(
                e.module,
                e.loc.file,
                vec![(GenericOwner::Enum(id), &e.generics)],
                Some(SelfTyOf::Enum(id)),
            )
        }
        SigScope::Trait(id) => {
            let t = &hir.traits[id];
            scope(
                t.module,
                t.loc.file,
                vec![(GenericOwner::Trait(id), &t.generics)],
                Some(SelfTyOf::Trait(id)),
            )
        }
        SigScope::Impl(id) | SigScope::ImplSelfTy(id) => {
            let imp = &hir.impls[id];
            let mut lex = scope(
                imp.module,
                imp.loc.file,
                vec![(GenericOwner::Impl(id), &imp.generics)],
                Some(SelfTyOf::Impl(id)),
            );
            if let SigScope::ImplSelfTy(_) = owner {
                lex.self_ty = None;
                lex.in_impl_self_type = true;
            }
            lex
        }
        SigScope::Fn(id) => {
            let f = &hir.functions[id];
            let mut lex = container_scope(hir, f.container, f.loc.file);
            lex.generics.push((GenericOwner::Fn(id), &f.generics));
            lex
        }
        SigScope::TypeAlias(id) => {
            let alias = &hir.type_aliases[id];
            let mut lex = container_scope(hir, alias.container, alias.loc.file);
            lex.generics
                .push((GenericOwner::TypeAlias(id), &alias.generics));
            lex
        }
        SigScope::Const(id) => {
            let c = &hir.consts[id];
            container_scope(hir, c.container, c.loc.file)
        }
        SigScope::Static(id) => {
            let s = &hir.statics[id];
            scope(s.module, s.loc.file, Vec::new(), None)
        }
    };
    lex.origin = ScopeOrigin::Signature(owner);
    lex
}

/// The scope inside a module, trait or impl: an associated item sees its
/// container's generic parameters and `Self`.
pub(crate) fn container_scope(hir: &Hir, container: Container, file: FileId) -> LexScope<'_> {
    match container {
        Container::Module(module) => scope(module, file, Vec::new(), None),
        Container::Trait(id) => {
            let t = &hir.traits[id];
            scope(
                t.module,
                file,
                vec![(GenericOwner::Trait(id), &t.generics)],
                Some(SelfTyOf::Trait(id)),
            )
        }
        Container::Impl(id) => {
            let imp = &hir.impls[id];
            scope(
                imp.module,
                file,
                vec![(GenericOwner::Impl(id), &imp.generics)],
                Some(SelfTyOf::Impl(id)),
            )
        }
    }
}

pub(crate) fn scope<'h>(
    module: ModuleId,
    file: FileId,
    generics: Vec<(GenericOwner, &'h GenericParams)>,
    self_ty: Option<SelfTyOf>,
) -> LexScope<'h> {
    LexScope {
        module,
        file,
        generics,
        self_ty,
        in_impl_self_type: false,
        origin: ScopeOrigin::Module,
        anon_const: None,
    }
}
