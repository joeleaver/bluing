//! `blu`, the Bluing command-line tool.

use std::{fs, path::Path, process::ExitCode};

use bluing::{CrateType, SourceProvider, VfsPath};
use bluing_base::LineIndex;

const USAGE: &str = "\
usage: blu check [--allow-unsafe] [--crate-type bin|lib] <main.blu>
       blu build [--allow-unsafe] [--crate-type bin|lib] [-o <out.wasm>] <main.blu>
       blu --version";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("check") => check(&args[1..], false),
        Some("build") => check(&args[1..], true),
        Some("--version" | "-V") => {
            println!("blu {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => usage_error(),
    }
}

fn usage_error() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

/// Checks the script crate rooted at the given file, and if `build`,
/// writes its wasm module: to `-o`'s file, or by default to the root's
/// name with `.wasm` in the current directory, as rustc names its output.
/// The crate is an executable unless `--crate-type lib` says otherwise,
/// as with `rustc main.rs`.
fn check(args: &[String], build: bool) -> ExitCode {
    let mut allow_unsafe = false;
    let mut crate_type = CrateType::Bin;
    let mut roots = Vec::new();
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--allow-unsafe" => allow_unsafe = true,
            "--crate-type" => match args.next().map(String::as_str) {
                Some("bin") => crate_type = CrateType::Bin,
                Some("lib") => crate_type = CrateType::Lib,
                Some(other) => {
                    eprintln!("blu: unknown crate type `{other}`");
                    return usage_error();
                }
                None => return usage_error(),
            },
            "-o" if build => match args.next() {
                Some(path) => output = Some(path.clone()),
                None => return usage_error(),
            },
            flag if flag.starts_with('-') => {
                eprintln!("blu: unknown option `{flag}`");
                return usage_error();
            }
            path => roots.push(path),
        }
    }
    let [root] = roots[..] else {
        return usage_error();
    };
    let output = output.unwrap_or_else(|| {
        let stem = Path::new(root).file_stem().unwrap_or_default();
        format!("{}.wasm", stem.to_string_lossy())
    });
    let root = match std::path::absolute(root) {
        Ok(path) => vfs_path(&path),
        Err(err) => {
            eprintln!("blu: cannot use {root}: {err}");
            return ExitCode::from(2);
        }
    };

    let options = bluing::Options {
        allow_unsafe,
        crate_type,
        ..Default::default()
    };
    let checked = match bluing::check(root, &Disk, &options) {
        Ok(checked) => checked,
        Err(missing) => {
            eprintln!("blu: cannot read {}", missing.0);
            return ExitCode::from(2);
        }
    };
    let cwd = std::env::current_dir().ok().map(|dir| vfs_path(&dir));
    for diagnostic in &checked.diagnostics {
        let file = checked.files.get(diagnostic.file);
        let pos = LineIndex::new(&file.text).line_col(diagnostic.range.start());
        let shown = cwd
            .as_ref()
            .and_then(|cwd| file.path.as_str().strip_prefix(&format!("{cwd}/")))
            .unwrap_or(file.path.as_str());
        let severity = if diagnostic.is_error() {
            "error"
        } else {
            "warning"
        };
        eprintln!(
            "{shown}:{}:{}: {severity}[{}]: {}",
            pos.line, pos.col, diagnostic.code, diagnostic.message
        );
    }
    let Some(module) = checked.module else {
        return ExitCode::FAILURE;
    };
    if build && let Err(err) = fs::write(&output, module) {
        eprintln!("blu: cannot write {output}: {err}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

/// An OS path as a `/`-separated virtual path.
fn vfs_path(path: &Path) -> VfsPath {
    VfsPath::new(path.to_string_lossy().replace('\\', "/"))
}

/// Reads script files from disk.
struct Disk;

impl SourceProvider for Disk {
    fn read(&self, path: &VfsPath) -> Option<String> {
        fs::read_to_string(path.as_str()).ok()
    }
}
