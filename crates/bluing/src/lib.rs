//! The Bluing compiler driver. [`check`] runs every phase on a script crate:
//! loading and parsing, name resolution, body lowering, signature types,
//! type checking of items and bodies (which evaluates the constants types
//! need, building their MIR when first needed), exhaustiveness checking on
//! the THIR of each body, and, for a crate without
//! errors, building the MIR of every body, promoting its constant
//! expressions behind references, evaluating its constants and statics,
//! borrow checking every body,
//! lowering it to runtime MIR, where the known-panics lint runs, collecting
//! what code generation compiles and, still without errors, generating
//! the crate's wasm module.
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

pub use bluing_codegen::lower::START;
pub use bluing_hir::{CrateType, MemoryProvider, MissingCrateRoot, SourceProvider, VfsPath};

#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Let the script use `unsafe`.
    pub allow_unsafe: bool,
    /// What the script compiles to, as rustc's `--crate-type`: a library
    /// by default (as the fixture oracle compiles), or an executable,
    /// which `blu` builds by default as `rustc main.rs` does.
    pub crate_type: CrateType,
    /// Also check the standard library's own items and bodies, as its tests
    /// do. Scripts trust it otherwise, as rustc trusts its precompiled one.
    pub check_std: bool,
}

/// The outcome of checking a script crate.
pub struct Checked {
    pub files: Files,
    /// Every diagnostic, ordered by file and position.
    pub diagnostics: Vec<Diagnostic>,
    /// The script's wasm module, if it has no errors: for a library, its
    /// functions that other crates could use exported by their paths; for
    /// an executable, WASI's `_start`, which runs `main`; and its memory.
    pub module: Option<Vec<u8>>,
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
            crate_type: options.crate_type,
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
    let mut module = None;
    // Like rustc, which stops before checking expectations when it found
    // errors.
    if !diagnostics.iter().any(Diagnostic::is_error) {
        // Promotion const checks constant contexts, and may evaluate
        // constants, which runs promoted MIR: the evaluator does both.
        let mut evaluator = Evaluator::new(&mut types, &mut queries);
        evaluator.promote_all();
        evaluator.evaluate_crates(&crates);
        // rustc evaluates constants and statics while checking items,
        // borrow checking the bodies it runs, then borrow checks every
        // body.
        evaluator.borrowck_all();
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
        let evaluated = std::mem::take(&mut evaluator.q.diagnostics);
        let evaluated = evaluator.q.lints.apply(evaluated);
        // Code generation, for a crate whose diagnostics at their lint
        // levels have no error, as rustc generates code only then.
        if !evaluated.iter().any(Diagnostic::is_error) {
            let script_reachability = &reachability[crates
                .iter()
                .position(|&k| k == script)
                .expect("the script is checked")];
            let exports = bluing_codegen::lower::exported_functions(
                &mut evaluator,
                &mono,
                script,
                script_reachability,
            );
            let entry = bluing_mir::mono::collector::entry(&mut evaluator, script);
            let lowered =
                bluing_codegen::lower::codegen_module(&mut evaluator, &mono, &exports, entry);
            module = Some(lowered.encode());
        }
        diagnostics.extend(evaluated);
        diagnostics.extend(queries.lints.unfulfilled_expectations());
    }
    let mut diagnostics = report_expansions_at_derives(&analysis.files, diagnostics);
    diagnostics.sort_by_key(|d| (d.file, d.range.start(), d.range.end()));
    // An unfulfilled expectation denied after code generation is still an
    // error: there is no module then.
    let module = module.filter(|_| !diagnostics.iter().any(Diagnostic::is_error));
    Ok(Checked {
        files: analysis.files,
        diagnostics,
        module,
    })
}

/// Validates every body's MIR: as built and promoted, its runtime MIR,
/// and the shims and constructors code generation needs. A problem is a compiler bug.
fn validate_all(evaluator: &mut Evaluator<'_, '_>, mono: &bluing_mir::mono::collector::MonoItems) {
    let promoted: Vec<_> = evaluator.promoted_mir().collect();
    let runtime: Vec<_> = evaluator.all_runtime_mir().collect();
    let bodies = promoted
        .iter()
        .chain(&runtime)
        .flat_map(|(_, mir)| std::iter::once(mir.body.clone()).chain(mir.promoted.iter().cloned()));
    let shims = mono.shims.values().chain(mono.ctors.values()).cloned();
    for body in bodies.chain(shims).collect::<Vec<_>>() {
        let mut env = body.owner.env(evaluator.cx);
        assert_valid(evaluator.cx, evaluator.q, &mut env, &body);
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
