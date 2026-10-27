//! The Bluing compiler driver. [`check`] runs every phase on a script crate:
//! loading and parsing, name resolution, body lowering, signature types,
//! type checking of bodies, and, for a crate without errors, building the
//! MIR of every body, promoting its constant expressions behind references,
//! evaluating its constants and statics, and lowering it to runtime MIR,
//! where the known-panics lint runs.
//!
//! The standard library is embedded; hosts only supply the script's files.

use std::collections::BTreeMap;

use bluing_base::Diagnostic;
use bluing_hir::body::BodyOwner;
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
    let mut analysis = bluing_hir::analyze(&graph, &provider)?;
    let mut lint_levels = std::mem::take(&mut analysis.lint_levels);
    let mut types = bluing_ty::collect(&analysis, &graph);
    let crates = if options.check_std {
        vec![std, script]
    } else {
        vec![script]
    };
    let results = bluing_typeck::typeck(&mut types, &analysis.bodies, &crates);
    let mut diagnostics = analysis.diagnostics.clone();
    diagnostics.extend(std::mem::take(&mut types.diagnostics));
    let mut diagnostics = lint_levels.apply(diagnostics);
    // Like rustc, which stops before checking expectations when it found
    // errors.
    if !diagnostics.iter().any(Diagnostic::is_error) {
        let mut mir = build_mir(&mut types, &analysis.bodies, &results, &lint_levels.scopes);
        for body in mir.values_mut() {
            bluing_mir::transform::simplify_cfg(body);
        }
        // Promotion const checks constant contexts, and may evaluate
        // constants, which runs promoted MIR: the evaluator does both.
        let mut evaluator = bluing_mir::interpret::Evaluator::new(&mut types, &mir, &lint_levels);
        evaluator.promote_all();
        evaluator.evaluate_crates(&crates);
        let mut promoted: Vec<_> = evaluator.promoted_mir().collect();
        promoted.sort_by_key(|&(owner, _)| owner);
        // As rustc lowers each body and its promoted constants after
        // borrow checking.
        let mut runtime = Vec::new();
        for (owner, mir) in &promoted {
            let mut lower = |body: &bluing_mir::mir::Body| {
                let mut body = body.clone();
                let mut env = bluing_typeck::BodyEnv::new(evaluator.cx, *owner);
                bluing_mir::transform::runtime_mir(evaluator.cx, &mut env, &mut body);
                body
            };
            let body = lower(&mir.body);
            let promoted: Vec<_> = mir.promoted.iter().map(|body| lower(body)).collect();
            runtime.push((*owner, body, promoted));
        }
        // The known-panics lint on every body, then on the constants
        // promoted out of them, which may need what it evaluated.
        for (owner, body, _) in &runtime {
            let found = bluing_mir::known_panics::lint_body(&mut evaluator, *owner, body);
            evaluator.diagnostics.extend(found);
        }
        for (owner, _, promoted) in &runtime {
            let found = bluing_mir::known_panics::lint_promoted(&mut evaluator, *owner, promoted);
            evaluator.diagnostics.extend(found);
        }
        let evaluated = std::mem::take(&mut evaluator.diagnostics);
        diagnostics.extend(lint_levels.apply(evaluated));
        for ((owner, mir), (_, body, runtime_promoted)) in promoted.iter().zip(&runtime) {
            validate_mir(&mut types, *owner, &mir.body);
            for body in &mir.promoted {
                validate_mir(&mut types, *owner, body);
            }
            validate_mir(&mut types, *owner, body);
            for body in runtime_promoted {
                validate_mir(&mut types, *owner, body);
            }
        }
        diagnostics.extend(lint_levels.unfulfilled_expectations());
    }
    let mut diagnostics = report_expansions_at_derives(&analysis.files, diagnostics);
    diagnostics.sort_by_key(|d| (d.file, d.range.start(), d.range.end()));
    Ok(Checked {
        files: analysis.files,
        diagnostics,
    })
}

/// Builds and validates the MIR of every body type checking checked.
fn build_mir(
    cx: &mut bluing_ty::TyCx<'_>,
    bodies: &BTreeMap<BodyOwner, bluing_hir::body::Body>,
    results: &BTreeMap<BodyOwner, bluing_typeck::TypeckResults>,
    lints: &bluing_hir::lint::LintScopes,
) -> BTreeMap<BodyOwner, bluing_mir::mir::Body> {
    let mut built = BTreeMap::new();
    for (owner, results) in results {
        let body = &bodies[owner];
        let scopes = bluing_mir::scope::scope_tree(body);
        let (thir, root) = bluing_mir::thir::build_thir(cx, bodies, body, results, &scopes, lints);
        let mut env = bluing_typeck::BodyEnv::new(cx, *owner);
        let mir = bluing_mir::build_mir(cx, &mut env, body, &thir, root, &scopes);
        validate_mir(cx, *owner, &mir);
        built.insert(*owner, mir);
    }
    built
}

/// Checks that `body`, `owner`'s MIR (or a constant promoted out of it), is
/// valid; one that is not is a bug in building it or a pass on it.
fn validate_mir(cx: &mut bluing_ty::TyCx<'_>, owner: BodyOwner, body: &bluing_mir::mir::Body) {
    let mut env = bluing_typeck::BodyEnv::new(cx, owner);
    let problems = bluing_mir::mir::validate(body, cx, &mut env);
    assert!(
        problems.is_empty(),
        "the MIR of {owner:?} ({:?}) is invalid: {problems:#?}\n{}",
        body.promoted,
        bluing_mir::mir::print_body(body, cx, Some(env.generics()))
    );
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
