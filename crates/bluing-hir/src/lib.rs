//! The module tree, HIR and name resolution of the Bluing compiler.
//!
//! [`analyze`] loads every crate of a [`CrateGraph`] through a
//! [`SourceProvider`], lowers all items to the [`Hir`], and resolves imports,
//! visibilities and every path in item signatures. It also finds the lint
//! level attributes, which decide how lints are reported.

pub mod body;
mod crate_graph;
pub mod effective_vis;
mod files;
pub mod hir;
mod ids;
pub mod lint;
mod lower;
mod name;
pub mod resolve;
mod vfs;

pub use bluing_base::{Diagnostic, FileId};
pub use bluing_syntax::ra_ap_syntax;
pub use crate_graph::{CrateData, CrateGraph, CrateKind, CrateType};
pub use files::{Expansion, FileData, Files};
pub use hir::Hir;
pub use ids::*;
pub use lower::{EXTENSION, MissingCrateRoot};
pub use name::Name;
pub use vfs::{Layered, MemoryProvider, SourceProvider, VfsPath};

pub use body::{Body, BodyOwner};
pub use resolve::Resolutions;

use std::collections::BTreeMap;

/// The result of analyzing a compilation.
pub struct Analysis {
    pub hir: Hir,
    pub files: Files,
    pub resolutions: Resolutions,
    pub bodies: BTreeMap<BodyOwner, Body>,
    /// The anonymous constants: array lengths, const arguments, repeat
    /// counts. Those with a body have it in `bodies`.
    pub anon_consts: body::AnonConsts,
    pub lint_levels: lint::LintLevels,
    /// Every diagnostic, ordered by file and position.
    pub diagnostics: Vec<Diagnostic>,
}

/// Loads, lowers and resolves every crate of `graph`.
pub fn analyze(
    graph: &CrateGraph,
    provider: &dyn SourceProvider,
) -> Result<Analysis, MissingCrateRoot> {
    let mut collected = lower::collect(graph, provider)?;
    let (resolutions, resolve_diagnostics) =
        resolve::resolve(&collected.hir, graph, collected.crate_roots);
    resolve::resolve_bound_vars(&mut collected.hir, &resolutions);
    let mut resolutions = resolutions;
    let entry_diagnostics =
        resolve::find_entry_fns(&collected.hir, graph, &collected.files, &mut resolutions);
    let anon_sources = std::mem::take(&mut resolutions.anon_const_sources);
    let (bodies, anon_consts, body_diagnostics) = body::lower_bodies(
        &collected.hir,
        graph,
        &resolutions,
        &collected.files,
        anon_sources,
    );
    let scopes = lint::LintScopes::build(&collected.hir, &collected.files);
    let (lint_levels, lint_diagnostics) = lint::LintLevels::new(scopes);
    let mut diagnostics = collected.diagnostics;
    diagnostics.extend(lint_diagnostics);
    diagnostics.extend(resolve_diagnostics);
    diagnostics.extend(entry_diagnostics);
    diagnostics.extend(body_diagnostics);
    diagnostics.sort_by_key(|d| (d.file, d.range.start(), d.range.end()));
    Ok(Analysis {
        hir: collected.hir,
        files: collected.files,
        resolutions,
        bodies,
        anon_consts,
        lint_levels,
        diagnostics,
    })
}
