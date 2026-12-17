//! Runs every fixture in `tests/fixtures` through Bluing and through rustc.
//!
//! Each fixture states what both compilers must do. On top of that, the
//! subset rule is checked directly: a fixture Bluing accepts must also be
//! accepted by rustc. rustc must be on `PATH`; the test fails without it.

mod support;

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use bluing_base::{LineIndex, Severity};
use support::{Fixture, check_files_with, expected, render};

#[test]
fn fixtures_agree_with_bluing_and_rustc() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("read tests/fixtures")
        .map(|entry| entry.expect("read a fixture entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures found in {}", dir.display());

    let mut failures = Vec::new();
    for path in &paths {
        let name = path
            .file_stem()
            .expect("fixture has a name")
            .to_string_lossy();
        let text = fs::read_to_string(path).expect("read fixture");
        let fixture = match Fixture::parse(&text) {
            Ok(fixture) => fixture,
            Err(err) => {
                failures.push(format!("{name}: bad fixture: {err}"));
                continue;
            }
        };
        let rejects = fixture
            .bluing
            .iter()
            .any(|&(severity, _)| severity == Severity::Error);
        if !rejects && !fixture.rustc_ok {
            failures.push(format!(
                "{name}: Bluing accepts a program rustc rejects, which breaks the subset rule"
            ));
        }
        let checked = check_files_with(&fixture.file_refs(), &fixture.options);
        let actual = expected(&checked);
        if actual != fixture.bluing {
            failures.push(format!(
                "{name}: Bluing reported {actual:?}, expected {:?}\n{}",
                fixture.bluing,
                render(&checked)
            ));
        }
        match run_rustc(&name, &fixture) {
            Ok(rustc) if rustc.ok == fixture.rustc_ok => {}
            Ok(rustc) => failures.push(format!(
                "{name}: rustc {}, but the fixture says it should {}{}",
                if rustc.ok {
                    "accepted it"
                } else {
                    "rejected it"
                },
                if fixture.rustc_ok { "accept" } else { "reject" },
                rustc
                    .first_error
                    .map_or_else(String::new, |error| format!("\n  rustc: {error}")),
            )),
            Err(err) => failures.push(format!("{name}: {err}")),
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

struct RustcOutcome {
    ok: bool,
    /// The first `error` line rustc printed, if it rejected the crate.
    first_error: Option<String>,
    stderr: String,
}

/// Compiles the fixture as a Rust library: the same files with `.rs` in
/// place of `.blu`.
fn run_rustc(name: &str, fixture: &Fixture) -> Result<RustcOutcome, String> {
    let dir = std::env::temp_dir().join(format!("bluing-oracle-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    for (path, text) in &fixture.files {
        let path = dir
            .join(path.strip_suffix(".blu").unwrap_or(path))
            .with_extension("rs");
        fs::create_dir_all(path.parent().expect("fixture files are in a directory"))
            .map_err(|err| format!("create {}: {err}", dir.display()))?;
        fs::write(&path, text).map_err(|err| format!("write {}: {err}", path.display()))?;
    }
    let root = Path::new(&fixture.files[0].0).with_extension("rs");
    let crate_type = match fixture.options.crate_type {
        bluing::CrateType::Bin => "bin",
        bluing::CrateType::Lib => "lib",
    };
    let output = Command::new("rustc")
        .args([
            "--edition",
            "2024",
            "--crate-type",
            crate_type,
            // Code generation runs the lints that MIR passes report
            // (`arithmetic_overflow`, `unconditional_panic`), which
            // checking alone skips, and Bluing compiles to wasm too.
            "--emit=obj",
            // Bluing targets wasm32, where `usize` is 32 bits.
            "--target",
            "wasm32-unknown-unknown",
            "-A",
            "warnings",
        ])
        .arg("--out-dir")
        .arg(&dir)
        .arg(dir.join(root))
        .output()
        .map_err(|err| format!("could not run rustc (is it on PATH?): {err}"))?;
    let _ = fs::remove_dir_all(&dir);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok(RustcOutcome {
        ok: output.status.success(),
        first_error: stderr
            .lines()
            .find(|line| line.starts_with("error"))
            .map(str::to_owned),
        stderr,
    })
}

/// The lints MIR passes report are reported where rustc reports them:
/// `long_running_const_eval` where the innermost function being evaluated
/// is (here a loop in a `const fn`), though at the level where the
/// evaluated constant is; the known-panics lint at each operation, also in
/// constants promoted out of generic functions that code generation evaluates
/// or other crates compile.
#[test]
fn mir_lints_are_where_rustcs_are() {
    for name in [
        "reject_long_running_const_eval",
        "reject_known_panics",
        "reject_known_panics_promoted",
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/{name}.blu"));
        let text = fs::read_to_string(path).expect("read the fixture");
        let fixture = Fixture::parse(&text).expect("a fixture");
        let checked = check_files_with(&fixture.file_refs(), &fixture.options);
        let bluing: Vec<String> = (checked.diagnostics.iter())
            .filter(|d| d.lint.is_some())
            .map(|d| {
                let pos = LineIndex::new(&checked.files.get(d.file).text).line_col(d.range.start());
                format!("{}:{}", pos.line, pos.col)
            })
            .collect();
        let rustc = run_rustc(name, &fixture).expect("run rustc");
        let mut lines = rustc.stderr.lines();
        let mut rustcs = Vec::new();
        while lines.any(|line| line.starts_with("error: ") && !line.starts_with("error: aborting"))
        {
            let at = lines
                .find_map(|line| line.trim().strip_prefix("--> "))
                .expect("rustc says where");
            let (_, pos) = at.split_once(':').expect("a position");
            rustcs.push(pos.to_owned());
        }
        assert_eq!(bluing, rustcs, "{name}");
    }
}

/// Scripts trust the standard library; this checks it, items and bodies,
/// once.
#[test]
fn the_standard_library_checks_cleanly() {
    let options = bluing::Options {
        check_std: true,
        ..Default::default()
    };
    let checked = check_files_with(&[("main.blu", "")], &options);
    assert!(checked.diagnostics.is_empty(), "{}", render(&checked));
}
