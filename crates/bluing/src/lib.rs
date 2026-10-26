//! The Bluing compiler driver. [`check`] runs every phase on a script crate:
//! loading and parsing, name resolution, body lowering, signature types, and
//! type checking of bodies.
//!
//! The standard library is embedded; hosts only supply the script's files.

use bluing_base::Diagnostic;
use bluing_hir::hir::Loc;
use bluing_hir::{CrateData, CrateGraph, CrateKind, Files, Layered, Name};

pub use bluing_hir::{MemoryProvider, MissingCrateRoot, SourceProvider, VfsPath};

#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Let the script use `unsafe`.
    pub allow_unsafe: bool,
    /// Also check the standard library's own items and bodies, as its tests
    /// do. Scripts trust it otherwise, as rustc trusts its precompiled one.
    pub check_std: bool,
}

/// The outcome of checking a script crate.
pub struct Checked {
    pub files: Files,
    /// Every diagnostic, ordered by file and position.
    pub diagnostics: Vec<Diagnostic>,
}

/// Checks the script crate rooted at `root`, reading its files from
/// `provider`.
pub fn check(
    root: VfsPath,
    provider: &dyn SourceProvider,
    options: &Options,
) -> Result<Checked, MissingCrateRoot> {
    let std_files = std_provider();
    let provider = Layered(vec![&std_files, provider]);
    let mut graph = CrateGraph::new();
    let std = graph.add(CrateData {
        name: Name::new("std"),
        root: VfsPath::new(bluing_std::ROOT),
        kind: CrateKind::Library,
        deps: Vec::new(),
    });
    let script = graph.add(CrateData {
        name: Name::new("script"),
        root,
        kind: CrateKind::Script {
            allow_unsafe: options.allow_unsafe,
        },
        deps: vec![std],
    });
    let analysis = bluing_hir::analyze(&graph, &provider)?;
    let mut types = bluing_ty::collect(&analysis, &graph);
    let crates = if options.check_std {
        vec![std, script]
    } else {
        vec![script]
    };
    bluing_typeck::typeck(&mut types, &analysis.bodies, &crates);
    let mut diagnostics = analysis.diagnostics.clone();
    diagnostics.extend(types.diagnostics);
    let mut diagnostics = report_expansions_at_derives(&analysis.files, diagnostics);
    diagnostics.sort_by_key(|d| (d.file, d.range.start(), d.range.end()));
    Ok(Checked {
        files: analysis.files,
        diagnostics,
    })
}

/// Moves the problems found in the impls derives generate to the derives
/// themselves, the only source the user wrote. They are left out when the
/// derived item has problems of its own, which the generated code (holding
/// copies of its field types) would only repeat.
fn report_expansions_at_derives(files: &Files, diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let in_item =
        |d: &Diagnostic, item: Loc| d.file == item.file && item.range.contains_range(d.range);
    let mut reported: Vec<Diagnostic> = Vec::new();
    for d in &diagnostics {
        let Some(origin) = &files.get(d.file).origin else {
            reported.push(d.clone());
            continue;
        };
        let item_has_problems = diagnostics
            .iter()
            .any(|other| files.get(other.file).origin.is_none() && in_item(other, origin.item));
        let mapped = Diagnostic::new(
            origin.site.file,
            origin.site.range,
            d.code,
            format!(
                "in the impl `derive({})` generates: {}",
                origin.derive, d.message
            ),
        );
        if !item_has_problems && !reported.contains(&mapped) {
            reported.push(mapped);
        }
    }
    reported
}

/// The standard library's files.
fn std_provider() -> MemoryProvider {
    let mut files = MemoryProvider::new();
    for (path, text) in bluing_std::files() {
        files.insert(VfsPath::new(format!("{}/{path}", bluing_std::DIR)), *text);
    }
    files
}
