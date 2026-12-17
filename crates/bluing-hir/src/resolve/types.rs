//! Resolution of the paths, bounds and lifetimes inside types.

use bluing_base::{Code, Diagnostic, FileId, TextRange};

use super::env::NameEnv;
use super::paths::{Expect, find_generic_param};
use super::signatures::SigScope;
use super::{LifetimeRes, PathRes, Res, SelfTyOf};
use crate::body::{AnonConstKind, BodyOwner};
use crate::hir::{
    AssocBindingValue, ConstExprPtr, GenericArg, GenericArgs, GenericParamKind, GenericParams,
    LifetimeRef, Path, PathKind, TypeBound, TypeRef, TypeRefKind, WherePredicate,
};
use crate::{GenericOwner, ModuleId};

/// Where the paths of a scope are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ScopeOrigin {
    /// Nowhere in particular: a module's scope, before an item sets it.
    Module,
    Signature(SigScope),
    Body(BodyOwner),
}

/// What the body of an anonymous constant may name of the generic
/// parameters around it, as rustc's constant ribs decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonConstRules {
    /// The constant is a lone name, maybe in braces (`N`, `{ N }`): it may
    /// name a const parameter, and is then that parameter.
    pub trivial: bool,
    pub kind: AnonConstKind,
}

/// A constant expression found while resolving: an anonymous constant to
/// lower as a body of its own, in the scope it is written in.
#[derive(Clone, Debug)]
pub(crate) struct AnonConstSource {
    pub syntax: AnonConstSyntax,
    pub origin: ScopeOrigin,
    pub kind: AnonConstKind,
}

#[derive(Clone, Debug)]
pub(crate) enum AnonConstSyntax {
    Expr(ConstExprPtr),
    /// A constant argument written as a type, a path to a constant
    /// (`Buffer<SIZE>`), as rustc makes it a constant whose body is the path.
    TypePath(bluing_base::FileId, TextRange),
}

/// The lexical context of a signature.
#[derive(Clone)]
pub(crate) struct LexScope<'h> {
    pub module: ModuleId,
    pub file: FileId,
    /// Generic parameter lists in scope, outermost first.
    pub generics: Vec<(GenericOwner, &'h GenericParams)>,
    /// What `Self` means here, if anything.
    pub self_ty: Option<SelfTyOf>,
    /// Resolving the self type of an impl, where `Self` is not allowed.
    pub in_impl_self_type: bool,
    pub origin: ScopeOrigin,
    /// In the body of an anonymous constant: what it may name.
    pub anon_const: Option<AnonConstRules>,
}

/// What a value path resolves to, without recording the resolution or
/// reporting errors (the path is resolved again, for real, later). Body
/// lowering uses it where Rust's syntax depends on resolution: whether an
/// assignee `S(a, b)` destructures a tuple struct or names a place.
pub(crate) fn peek_value_path(
    env: &NameEnv<'_>,
    scope: &LexScope<'_>,
    path: &Path,
    path_count: usize,
    lifetime_count: usize,
) -> PathRes {
    let mut diagnostics = Vec::new();
    let mut paths = vec![None; path_count];
    let mut lifetimes = vec![None; lifetime_count];
    let mut resolver = TypeResolver {
        env,
        diagnostics: &mut diagnostics,
        paths: &mut paths,
        lifetimes: &mut lifetimes,
        anon_consts: &mut Vec::new(),
        locals: None,
    };
    resolver.path_res(scope, path, Expect::Value)
}

/// Resolves the paths and lifetimes in types, recording each resolution in
/// the given tables (indexed by path and lifetime id).
pub(crate) struct TypeResolver<'e, 'o> {
    pub env: &'e NameEnv<'e>,
    pub diagnostics: &'o mut Vec<Diagnostic>,
    pub paths: &'o mut [Option<PathRes>],
    pub lifetimes: &'o mut [Option<LifetimeRes>],
    /// The anonymous constants found, to lower once resolving is done.
    pub(crate) anon_consts: &'o mut Vec<AnonConstSource>,
    /// In a body: the local variables around each constant argument, which
    /// it may not use.
    pub(crate) locals: Option<&'o crate::body::OuterLocals>,
}

impl TypeResolver<'_, '_> {
    pub(super) fn error(
        &mut self,
        file: FileId,
        range: TextRange,
        code: Code,
        message: impl Into<String>,
    ) {
        self.diagnostics
            .push(Diagnostic::new(file, range, code, message));
    }

    pub(crate) fn resolve_type(&mut self, scope: &LexScope<'_>, ty: &TypeRef) {
        match &ty.kind {
            TypeRefKind::Path(path) => self.resolve_path(scope, path, Expect::Type),
            TypeRefKind::Reference {
                lifetime, inner, ..
            } => {
                if let Some(lifetime) = lifetime {
                    self.resolve_lifetime(scope, lifetime);
                }
                self.resolve_type(scope, inner);
            }
            TypeRefKind::RawPtr { inner, .. } | TypeRefKind::Slice(inner) => {
                self.resolve_type(scope, inner)
            }
            TypeRefKind::Array { elem, len } => {
                self.resolve_type(scope, elem);
                if let Some(len) = len {
                    self.anon_const(scope, len, AnonConstKind::ConstArg);
                }
            }
            TypeRefKind::Tuple(types) => {
                for ty in types {
                    self.resolve_type(scope, ty);
                }
            }
            TypeRefKind::FnPtr { params, ret, .. } => {
                for ty in params {
                    self.resolve_type(scope, ty);
                }
                self.resolve_type(scope, ret);
            }
            TypeRefKind::ImplTrait(bounds) | TypeRefKind::DynTrait(bounds) => {
                for bound in bounds {
                    self.resolve_bound(scope, bound);
                }
            }
            TypeRefKind::Never | TypeRefKind::Infer | TypeRefKind::Error => {}
        }
    }

    pub(crate) fn resolve_bound(&mut self, scope: &LexScope<'_>, bound: &TypeBound) {
        match bound {
            TypeBound::Trait { path, .. } => self.resolve_path(scope, path, Expect::Trait),
            TypeBound::Lifetime(lifetime) => self.resolve_lifetime(scope, lifetime),
            TypeBound::Error => {}
        }
    }

    pub(crate) fn resolve_trait_ref(&mut self, scope: &LexScope<'_>, path: &Path) {
        self.resolve_path(scope, path, Expect::Trait);
    }

    pub(crate) fn resolve_generics(&mut self, scope: &LexScope<'_>, generics: &GenericParams) {
        for param in &generics.params {
            match &param.kind {
                GenericParamKind::Lifetime { bounds, .. } => {
                    for lifetime in bounds {
                        self.resolve_lifetime(scope, lifetime);
                    }
                }
                GenericParamKind::Type { bounds, default } => {
                    for bound in bounds {
                        self.resolve_bound(scope, bound);
                    }
                    if let Some(default) = default {
                        self.resolve_type(scope, default);
                    }
                }
                GenericParamKind::Const { ty, default } => {
                    self.resolve_type(scope, ty);
                    if let Some(default) = default {
                        self.anon_const(scope, default, AnonConstKind::ConstArg);
                    }
                }
            }
        }
        for predicate in &generics.where_predicates {
            match predicate {
                WherePredicate::Type { ty, bounds } => {
                    self.resolve_type(scope, ty);
                    for bound in bounds {
                        self.resolve_bound(scope, bound);
                    }
                }
                WherePredicate::Lifetime { lifetime, bounds } => {
                    self.resolve_lifetime(scope, lifetime);
                    for bound in bounds {
                        self.resolve_lifetime(scope, bound);
                    }
                }
            }
        }
    }

    pub(crate) fn resolve_lifetime(&mut self, scope: &LexScope<'_>, lifetime: &LifetimeRef) {
        let res = match lifetime.name.as_str() {
            "static" => LifetimeRes::Static,
            "_" => LifetimeRes::Anonymous,
            _ => match find_generic_param(scope, &lifetime.name, |kind| {
                matches!(kind, GenericParamKind::Lifetime { .. })
            }) {
                Some(_) if scope.anon_const.is_some() => {
                    let message = "generic parameters may not be used in const operations";
                    self.error(scope.file, lifetime.range, Code::NonConst, message);
                    LifetimeRes::Error
                }
                Some(id) => LifetimeRes::Param(id),
                None => {
                    let message = format!("use of undeclared lifetime `'{}`", lifetime.name);
                    self.error(
                        scope.file,
                        lifetime.range,
                        Code::UndeclaredLifetime,
                        message,
                    );
                    LifetimeRes::Error
                }
            },
        };
        self.lifetimes[lifetime.id.0 as usize] = Some(res);
    }

    pub(crate) fn resolve_generic_args(&mut self, scope: &LexScope<'_>, args: &GenericArgs) {
        for arg in &args.args {
            match arg {
                GenericArg::Type(TypeRef {
                    kind: TypeRefKind::Path(path),
                    range,
                }) => {
                    self.resolve_path(scope, path, Expect::GenericArg);
                    // A lone name of a value: an anonymous constant whose body
                    // is the path. A const parameter is the parameter.
                    let res = self.paths[path.id.0 as usize].map(|res| res.base);
                    if let Some(Res::Def(def)) = res
                        && def.is_value()
                        && is_lone_name(path)
                    {
                        self.anon_consts.push(AnonConstSource {
                            syntax: AnonConstSyntax::TypePath(scope.file, *range),
                            origin: scope.origin,
                            kind: AnonConstKind::ConstArg,
                        });
                    }
                }
                GenericArg::Type(ty) => self.resolve_type(scope, ty),
                GenericArg::Lifetime(lifetime) => self.resolve_lifetime(scope, lifetime),
                // Constant expressions are bodies of their own.
                GenericArg::Const(expr) => self.anon_const(scope, expr, AnonConstKind::ConstArg),
            }
        }
        for binding in &args.bindings {
            if let Some(args) = &binding.args {
                self.resolve_generic_args(scope, args);
            }
            match &binding.value {
                AssocBindingValue::Type(ty) => self.resolve_type(scope, ty),
                AssocBindingValue::Bounds(bounds) => {
                    for bound in bounds {
                        self.resolve_bound(scope, bound);
                    }
                }
            }
        }
    }

    /// Records the anonymous constant `expr`, written in `scope`.
    pub(crate) fn anon_const(
        &mut self,
        scope: &LexScope<'_>,
        expr: &ConstExprPtr,
        kind: AnonConstKind,
    ) {
        self.anon_consts.push(AnonConstSource {
            syntax: AnonConstSyntax::Expr(expr.clone()),
            origin: scope.origin,
            kind,
        });
    }

    /// Resolves a path in a value position: `f`, `Enum::Variant`, `CONST`.
    pub(crate) fn resolve_value_path(&mut self, scope: &LexScope<'_>, path: &Path) {
        self.resolve_path(scope, path, Expect::Value);
    }

    /// Resolves the path of a struct literal or struct pattern.
    pub(crate) fn resolve_struct_path(&mut self, scope: &LexScope<'_>, path: &Path) {
        self.resolve_path(scope, path, Expect::Struct);
    }

    fn resolve_path(&mut self, scope: &LexScope<'_>, path: &Path, expect: Expect) {
        let res = self.path_res(scope, path, expect);
        self.paths[path.id.0 as usize] = Some(res);
        for segment in &path.segments {
            if let Some(args) = &segment.args {
                self.resolve_generic_args(scope, args);
            }
        }
    }
}

/// Whether `path` is a lone name without generic arguments, which as a
/// constant may name a const parameter (rustc's
/// `is_potential_trivial_const_arg`).
pub(crate) fn is_lone_name(path: &Path) -> bool {
    path.kind == PathKind::Plain
        && path.qself.is_none()
        && matches!(path.segments.as_slice(), [segment] if segment.args.is_none())
}
