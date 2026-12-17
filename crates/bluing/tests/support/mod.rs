//! Shared helpers: check a script from in-memory files, and parse fixtures.

#![allow(dead_code)] // Each test binary uses a different subset.

use bluing::{Checked, MemoryProvider, Options, VfsPath, check};
use bluing_base::{Code, LineIndex, Severity};

/// The directory script files live under in tests.
pub const ROOT_DIR: &str = "/script";

/// Checks a script crate whose files are `(path relative to the crate
/// directory, text)`; the first file is the crate root.
pub fn check_files(files: &[(&str, &str)]) -> Checked {
    check_files_with(files, &Options::default())
}

pub fn check_files_with(files: &[(&str, &str)], options: &Options) -> Checked {
    let mut provider = MemoryProvider::new();
    for (path, text) in files {
        provider.insert(VfsPath::new(format!("{ROOT_DIR}/{path}")), *text);
    }
    let root = VfsPath::new(format!("{ROOT_DIR}/{}", files[0].0));
    let checked = check(root, &provider, options).expect("the crate root exists");
    // A crate without errors has a module, which is valid wasm.
    let has_errors = checked.diagnostics.iter().any(|d| d.is_error());
    assert_eq!(
        checked.module.is_none(),
        has_errors,
        "a module unless errors"
    );
    if let Some(module) = &checked.module {
        wasmparser::validate(module).expect("the module is valid wasm");
    }
    checked
}

/// The codes of every diagnostic, in order.
pub fn codes(checked: &Checked) -> Vec<Code> {
    checked.diagnostics.iter().map(|d| d.code).collect()
}

/// The severity and code of every diagnostic, in order.
pub fn expected(checked: &Checked) -> Vec<(Severity, Code)> {
    checked
        .diagnostics
        .iter()
        .map(|d| (d.severity, d.code))
        .collect()
}

/// Every diagnostic rendered as `path:line:col: code: message`, for failure
/// messages.
pub fn render(checked: &Checked) -> String {
    checked
        .diagnostics
        .iter()
        .map(|d| {
            let file = checked.files.get(d.file);
            let pos = LineIndex::new(&file.text).line_col(d.range.start());
            format!(
                "{}:{}:{}: {}{}: {}\n",
                file.path,
                pos.line,
                pos.col,
                if d.is_error() { "" } else { "warning: " },
                d.code,
                d.message
            )
        })
        .collect()
}

/// A test case written as one file:
///
/// ```text
/// // bluing: ok                 (or a comma-separated list of codes,
/// //                              warnings as `warning(code)`)
/// // rustc: ok                  (or `error`)
/// // options: allow-unsafe, bin (optional; `bin` compiles an executable,
/// //                              as `--crate-type bin`)
/// //- main.blu                  (optional; starts a file, default main.blu)
/// ...source...
/// ```
pub struct Fixture {
    pub files: Vec<(String, String)>,
    /// The diagnostics Bluing must report, in order. Empty means none.
    pub bluing: Vec<(Severity, Code)>,
    pub rustc_ok: bool,
    pub options: Options,
}

impl Fixture {
    pub fn parse(text: &str) -> Result<Fixture, String> {
        let mut lines = text.lines().peekable();
        let bluing = header(lines.next(), "bluing")?;
        let rustc = header(lines.next(), "rustc")?;
        let mut options = Options::default();
        if let Some(value) = lines
            .peek()
            .and_then(|line| line.strip_prefix("// options:"))
        {
            for option in value.split(',').map(str::trim) {
                match option {
                    "allow-unsafe" => options.allow_unsafe = true,
                    "bin" => options.crate_type = bluing::CrateType::Bin,
                    other => return Err(format!("unknown option `{other}`")),
                }
            }
            lines.next();
        }
        let bluing = if bluing == "ok" {
            Vec::new()
        } else {
            bluing
                .split(',')
                .map(|name| {
                    let name = name.trim();
                    let (severity, code) = match name
                        .strip_prefix("warning(")
                        .and_then(|rest| rest.strip_suffix(')'))
                    {
                        Some(code) => (Severity::Warning, code),
                        None => (Severity::Error, name),
                    };
                    let code = Code::from_name(code).ok_or(format!("unknown code `{name}`"))?;
                    Ok((severity, code))
                })
                .collect::<Result<_, String>>()?
        };
        let rustc_ok = match rustc.as_str() {
            "ok" => true,
            "error" => false,
            other => {
                return Err(format!(
                    "`// rustc:` must be `ok` or `error`, not `{other}`"
                ));
            }
        };
        let mut files: Vec<(String, String)> = Vec::new();
        for line in lines {
            if let Some(path) = line.strip_prefix("//- ") {
                files.push((path.trim().to_owned(), String::new()));
                continue;
            }
            if files.is_empty() {
                files.push(("main.blu".to_owned(), String::new()));
            }
            let text = &mut files.last_mut().expect("a file was just pushed").1;
            text.push_str(line);
            text.push('\n');
        }
        if files.is_empty() {
            return Err("a fixture needs some source".to_owned());
        }
        Ok(Fixture {
            files,
            bluing,
            rustc_ok,
            options,
        })
    }

    pub fn file_refs(&self) -> Vec<(&str, &str)> {
        self.files
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .collect()
    }
}

fn header(line: Option<&str>, key: &str) -> Result<String, String> {
    line.and_then(|line| line.strip_prefix(&format!("// {key}:")))
        .map(|value| value.trim().to_owned())
        .ok_or(format!("expected a `// {key}: ...` header line"))
}
