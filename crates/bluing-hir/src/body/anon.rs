//! Anonymous constants: the constant expressions written in types and
//! expressions (array lengths, const arguments and defaults, repeat
//! counts) and enum discriminants, each a body of its own, as rustc's
//! anon consts. They are found while resolving signatures and bodies, and
//! lowered after them.

use std::collections::{BTreeMap, HashMap, VecDeque};

use bluing_base::{Diagnostic, FileId, TextRange};
use bluing_syntax::ra_ap_syntax::{AstNode, ast};
use std::ops::Index;

use la_arena::Arena;

use super::lower::{BodySource, lower, owner_scope};
use super::resolve::resolve_paths;
use super::{Body, BodyOwner, Expr, PathExpr};
use crate::resolve::{
    AnonConstRules, AnonConstSource, AnonConstSyntax, LexScope, NameEnv, Res, ScopeOrigin,
    is_lone_name, sig_scope,
};
use crate::{AnonConstId, CrateGraph, Files, GenericParamId, Hir, Name, Resolutions};

/// What an anonymous constant is written as.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AnonConstKind {
    /// An array length, or a const generic argument or default.
    ConstArg,
    /// The count of a repeat expression (`[0; N]`), which may use type
    /// parameters, as rustc allows for backwards compatibility.
    RepeatCount,
    /// An enum variant's written discriminant (`A = 1`), which may use no
    /// generic parameters, even as a lone name.
    Discriminant,
}

#[derive(Clone, Debug)]
pub struct AnonConst {
    pub file: FileId,
    /// The expression, or the path type of a constant argument written as a
    /// type (`Buffer<SIZE>`).
    pub range: TextRange,
    /// Where it is written, whose scope its paths are resolved in.
    pub parent: ScopeOrigin,
    pub kind: AnonConstKind,
    /// A constant argument that is only a const parameter's name (`N`,
    /// `{ N }`) has no body: it is the parameter, as rustc lowers it.
    pub param: Option<GenericParamId>,
}

/// Every anonymous constant, found by where it is written.
#[derive(Debug, Default)]
pub struct AnonConsts {
    consts: Arena<AnonConst>,
    by_loc: HashMap<(FileId, TextRange), AnonConstId>,
}

impl AnonConsts {
    /// The anonymous constant written at `range` of `file`.
    pub fn find(&self, file: FileId, range: TextRange) -> Option<AnonConstId> {
        self.by_loc.get(&(file, range)).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (AnonConstId, &AnonConst)> {
        self.consts.iter()
    }
}

impl Index<AnonConstId> for AnonConsts {
    type Output = AnonConst;

    fn index(&self, id: AnonConstId) -> &AnonConst {
        &self.consts[id]
    }
}

/// The names of the local variables in scope where each anonymous
/// constant of a body is written, which its body may not use.
pub(crate) type OuterLocals = HashMap<(FileId, TextRange), Vec<Name>>;

/// Lowers the anonymous constants found so far, and those found in them.
pub(super) fn lower_anon_consts(
    cx: &AnonCx<'_>,
    pending: Vec<AnonConstSource>,
    outer_locals: &OuterLocals,
    anon: &mut AnonConsts,
    bodies: &mut BTreeMap<BodyOwner, Body>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut pending: VecDeque<_> = pending.into();
    while let Some(source) = pending.pop_front() {
        let (file, range) = match &source.syntax {
            AnonConstSyntax::Expr(ptr) => (ptr.file, ptr.value.syntax_node_ptr().text_range()),
            AnonConstSyntax::TypePath(file, range) => (*file, *range),
        };
        if anon.find(file, range).is_some() {
            continue;
        }
        let id = anon.consts.alloc(AnonConst {
            file,
            range,
            parent: source.origin,
            kind: source.kind,
            param: None,
        });
        anon.by_loc.insert((file, range), id);
        let owner = BodyOwner::AnonConst(id);
        let tree = cx.files.get(file).tree.syntax().clone();
        let body_source = match &source.syntax {
            AnonConstSyntax::Expr(ptr) => BodySource::Init(ptr.value.to_node(&tree)),
            AnonConstSyntax::TypePath(..) => {
                let path = tree
                    .covering_element(range)
                    .ancestors()
                    .find_map(ast::PathType::cast)
                    .filter(|ty| ty.syntax().text_range() == range)
                    .and_then(|ty| ty.path())
                    .expect("a constant argument written as a type is a path type");
                BodySource::ConstPath(path)
            }
        };
        let mut scope = anon_scope(cx.hir, anon, id);
        let outer = outer_locals
            .get(&(file, range))
            .cloned()
            .unwrap_or_default();
        let hygienic = cx.files.get(file).origin.is_some();
        let mut body = lower(
            cx.env,
            owner,
            file,
            scope.clone(),
            &body_source,
            hygienic,
            outer,
            &mut OuterLocals::new(),
            diagnostics,
        );
        // rustc's AST lowering makes only a constant argument a parameter.
        let trivial = source.kind != AnonConstKind::Discriminant && lone_name(&body).is_some();
        scope.anon_const = Some(AnonConstRules {
            trivial,
            kind: source.kind,
        });
        let found = resolve_paths(
            cx.hir,
            cx.graph,
            cx.resolutions,
            &scope,
            &mut body,
            outer_locals,
            diagnostics,
        );
        match lone_param(&body).filter(|_| trivial) {
            Some(param) => anon.consts[id].param = Some(param),
            None => {
                pending.extend(found);
                bodies.insert(owner, body);
            }
        }
    }
}

/// What lowering anonymous constants needs of the compilation.
pub(super) struct AnonCx<'a> {
    pub hir: &'a Hir,
    pub graph: &'a CrateGraph,
    pub resolutions: &'a Resolutions,
    pub files: &'a Files,
    pub env: &'a NameEnv<'a>,
}

/// The scope of anonymous constant `id`'s body: the scope it is written
/// in, without its rules for constants (its own are set once lowered).
fn anon_scope<'h>(hir: &'h Hir, anon: &AnonConsts, id: AnonConstId) -> LexScope<'h> {
    let c = &anon[id];
    let mut scope = match c.parent {
        ScopeOrigin::Signature(owner) => sig_scope(hir, owner),
        ScopeOrigin::Body(BodyOwner::AnonConst(parent)) => anon_scope(hir, anon, parent),
        ScopeOrigin::Body(parent) => owner_scope(hir, parent, c.file),
        ScopeOrigin::Module => unreachable!("anonymous constants are in items"),
    };
    scope.file = c.file;
    scope.origin = ScopeOrigin::Body(BodyOwner::AnonConst(id));
    scope.anon_const = None;
    scope
}

/// The const parameter a constant's body is the lone name of, if it is.
fn lone_param(body: &Body) -> Option<GenericParamId> {
    let path = lone_name(body)?;
    match body.path_res(path)?.base {
        Res::GenericParam(param) if body.path_res(path)?.unresolved_segments == 0 => Some(param),
        _ => None,
    }
}

/// The lone name a constant's body is, maybe in braces (rustc's
/// `is_potential_trivial_const_arg`).
fn lone_name(body: &Body) -> Option<&crate::hir::Path> {
    let mut root = &body.exprs[body.root];
    if let Expr::Block(block) = root
        && block.target.is_none()
        && block.stmts.is_empty()
        && let Some(tail) = block.tail
    {
        root = &body.exprs[tail];
    }
    match root {
        Expr::Path(PathExpr::Item(path)) if is_lone_name(path) => Some(path),
        _ => None,
    }
}
