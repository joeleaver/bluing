//! Resolves the item paths and types written inside a body, once lowering
//! has resolved its local variables.

use bluing_base::Diagnostic;

use super::anon::OuterLocals;
use super::{AnonConstKind, Body, Expr, Pat, PathExpr, Stmt};
use crate::resolve::{AnonConstSource, LexScope, NameEnv, TypeResolver};
use crate::{CrateGraph, Hir, Resolutions};

/// Resolves `body`'s paths in `scope`, and returns the anonymous constants
/// written in it. `locals` are the local variables around the constant
/// arguments in it, which they may not use.
pub(super) fn resolve_paths(
    hir: &Hir,
    graph: &CrateGraph,
    resolutions: &Resolutions,
    scope: &LexScope<'_>,
    body: &mut Body,
    locals: &OuterLocals,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<AnonConstSource> {
    let env = NameEnv::finished(hir, graph, resolutions);
    let mut anon_consts = Vec::new();
    let mut resolver = TypeResolver {
        env: &env,
        diagnostics,
        paths: &mut body.paths,
        lifetimes: &mut body.lifetimes,
        anon_consts: &mut anon_consts,
        locals: Some(locals),
    };
    for (_, expr) in body.exprs.iter() {
        match expr {
            Expr::Path(PathExpr::Item(path)) => resolver.resolve_value_path(scope, path),
            Expr::Struct { path, .. } => resolver.resolve_struct_path(scope, path),
            Expr::MethodCall {
                generic_args: Some(args),
                ..
            } => resolver.resolve_generic_args(scope, args),
            Expr::Cast { ty, .. } => resolver.resolve_type(scope, ty),
            Expr::Repeat { count, .. } => {
                resolver.anon_const(scope, count, AnonConstKind::RepeatCount)
            }
            Expr::Block(block) => {
                for stmt in &block.stmts {
                    if let Stmt::Let { ty: Some(ty), .. } = stmt {
                        resolver.resolve_type(scope, ty);
                    }
                }
            }
            _ => {}
        }
    }
    for (_, pat) in body.pats.iter() {
        match pat {
            Pat::Struct { path, .. } => resolver.resolve_struct_path(scope, path),
            Pat::TupleStruct { path, .. } => resolver.resolve_value_path(scope, path),
            // Path, literal and range patterns hold expressions, resolved
            // above.
            _ => {}
        }
    }
    anon_consts
}
