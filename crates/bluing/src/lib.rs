//! The Bluing compiler driver. [`check`] runs every phase on a script crate:
//! loading and parsing, name resolution, body lowering, signature types,
//! type checking of items and bodies (which evaluates the constants types
//! need, building their MIR when first needed), exhaustiveness checking on
//! the THIR of each body, and, for a crate without
//! errors, building the MIR of every body, promoting its constant
//! expressions behind references, evaluating its constants and statics,
//! and lowering it to runtime MIR, where the known-panics lint runs.
//!
//! The standard library is embedded; hosts only supply the script's files.

use bluing_base::Diagnostic;
use bluing_hir::BodyOwner;
use bluing_hir::hir::Loc;
use bluing_hir::{CrateData, CrateGraph, CrateKind, Files, Layered, Name};
use bluing_mir::Queries;
use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::assert_valid;
use bluing_mir::mono::Reachability;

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
    let lint_levels = std::mem::take(&mut analysis.lint_levels);
    let mut types = bluing_ty::collect(&analysis, &graph);
    let crates = if options.check_std {
        vec![std, script]
    } else {
        vec![script]
    };
    // Type checking evaluates the constants in types when it needs them,
    // which builds and runs their MIR (and the MIR of what they call).
    let mut queries = Queries::new(lint_levels, &crates);
    bluing_typeck::check_items(&mut types, &mut queries, &crates);
    for &owner in analysis.bodies.keys() {
        let _ = queries.typeck(&mut types, owner);
    }
    // Then exhaustiveness and refutability, on the THIR of each body that
    // type checked, as rustc's `check_match` before building MIR.
    for &owner in analysis.bodies.keys() {
        let _ = queries.check_match(&mut types, owner);
    }
    let mut diagnostics = analysis.diagnostics.clone();
    diagnostics.extend(std::mem::take(&mut types.diagnostics));
    diagnostics.extend(std::mem::take(&mut queries.diagnostics));
    let mut diagnostics = queries.lints.apply(diagnostics);
    // Like rustc, which stops before checking expectations when it found
    // errors.
    if !diagnostics.iter().any(Diagnostic::is_error) {
        // Promotion const checks constant contexts, and may evaluate
        // constants, which runs promoted MIR: the evaluator does both.
        let mut evaluator = Evaluator::new(&mut types, &mut queries);
        evaluator.promote_all();
        evaluator.evaluate_crates(&crates);
        let mut owners: Vec<BodyOwner> = evaluator.promoted_mir().map(|(owner, _)| owner).collect();
        owners.sort();
        // As rustc lowers each body and its promoted constants after
        // borrow checking, and lints them: every body, then the constants
        // promoted out of them, which may need what it evaluated.
        for &owner in &owners {
            let runtime = evaluator
                .runtime_mir(owner)
                .expect("a promoted body lowers");
            let found = bluing_mir::known_panics::lint_body(&mut evaluator, owner, &runtime.body);
            evaluator.q.diagnostics.extend(found);
        }
        // What code generation compiles, which evaluates the constants of
        // generic functions with their arguments, and decides where the
        // lint runs on promoted constants.
        let reachability: Vec<Reachability> = (crates.iter())
            .map(|&krate| Reachability::compute(&mut evaluator, krate))
            .collect();
        evaluator.q.build_other_crates();
        let roots: Vec<_> = crates.iter().copied().zip(&reachability).collect();
        let mut mono = bluing_mir::mono::collector::collect(&mut evaluator, &roots);
        evaluator.q.diagnostics.append(&mut mono.diagnostics);
        // rustc lays out what it compiles only after collecting it all
        // without errors.
        if !evaluator.q.diagnostics.iter().any(Diagnostic::is_error)
            && let Some(too_big) = bluing_mir::mono::layouts::check_layouts(&mut evaluator, &mono)
        {
            evaluator.q.diagnostics.push(too_big);
        }
        for &owner in &owners {
            let encoded = match owner {
                BodyOwner::Fn(id) => reachability.iter().any(|r| r.encodes_mir(evaluator.cx, id)),
                _ => false,
            };
            let runtime = evaluator
                .runtime_mir(owner)
                .expect("a promoted body lowers");
            let found = bluing_mir::known_panics::lint_promoted(
                &mut evaluator,
                owner,
                &runtime.promoted,
                encoded,
            );
            evaluator.q.diagnostics.extend(found);
        }
        validate_all(&mut evaluator, &mono);
        // Type checking the standard library's bodies code generation
        // needs reports nothing: it is checked by a test.
        let late = std::mem::take(&mut evaluator.cx.diagnostics);
        evaluator.q.diagnostics.extend(late);
        let evaluated = std::mem::take(&mut queries.diagnostics);
        diagnostics.extend(queries.lints.apply(evaluated));
        diagnostics.extend(queries.lints.unfulfilled_expectations());
    }
    let mut diagnostics = report_expansions_at_derives(&analysis.files, diagnostics);
    diagnostics.sort_by_key(|d| (d.file, d.range.start(), d.range.end()));
    Ok(Checked {
        files: analysis.files,
        diagnostics,
    })
}

/// Validates every body's MIR: as built and promoted, its runtime MIR,
/// and the shims code generation needs. A problem is a compiler bug.
fn validate_all(evaluator: &mut Evaluator<'_, '_>, mono: &bluing_mir::mono::collector::MonoItems) {
    let promoted: Vec<_> = evaluator.promoted_mir().collect();
    let runtime: Vec<_> = evaluator.all_runtime_mir().collect();
    let bodies = promoted.iter().chain(&runtime).flat_map(|(owner, mir)| {
        std::iter::once(mir.body.clone())
            .chain(mir.promoted.iter().cloned())
            .map(move |body| (*owner, body))
    });
    let shims = mono.shims.values().map(|body| (body.owner, body.clone()));
    for (owner, body) in bodies.chain(shims).collect::<Vec<_>>() {
        let mut env = bluing_typeck::BodyEnv::new(evaluator.cx, owner);
        assert_valid(evaluator.cx, evaluator.q, &mut env, owner, &body);
    }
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
