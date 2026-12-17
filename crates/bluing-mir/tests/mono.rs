//! Checks the monomorphization collector against rustc's: each program in
//! `tests/mono` has the items of its own that code generation compiles in
//! `NAME.mono`, which `mono/rustc-mono.py` makes from rustc's
//! `-Zprint-mono-items`.

mod support;

use std::fs;
use std::path::Path;

#[test]
fn mono_items_are_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mono");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/mono")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let expected = fs::read_to_string(program.with_extension("mono")).unwrap_or_default();
        let actual = support::mono_items_of(&text);
        if actual.trim_end() != expected.trim_end() {
            let name = program.file_stem().expect("a name").to_string_lossy();
            failures.push(format!("{name}: expected\n{expected}\nfound\n{actual}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
