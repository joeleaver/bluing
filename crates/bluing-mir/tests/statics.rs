//! Checks evaluated statics against rustc's: each program in
//! `tests/statics` has its statics' memory, byte for byte, in
//! `NAME.statics`, which `statics/rustc-statics.py` makes from rustc's.

mod support;

use std::fs;
use std::path::Path;

#[test]
fn statics_are_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/statics");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/statics")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let expected = fs::read_to_string(program.with_extension("statics"))
            .expect("the expected statics exist");
        let actual = support::statics_of(&text);
        if actual.trim_end() != expected.trim_end() {
            let name = program.file_stem().expect("a name").to_string_lossy();
            failures.push(format!("{name}: expected\n{expected}\nfound\n{actual}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
