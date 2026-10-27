//! Checks runtime MIR against rustc's: each program in `tests/runtime`
//! names the items (`// runtime: f, g`) whose MIR after the passes after
//! borrow checking (drop elaboration and the others before rustc's
//! known-panics lint) must print as in `NAME.ITEM.mir`, which
//! `mir/rustc-mir.py --runtime` gives for rustc. Every body is validated
//! too.

mod support;

use std::fs;
use std::path::Path;

#[test]
fn runtime_mir_is_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/runtime");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/runtime")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let name = program.file_stem().expect("a name").to_string_lossy();
        let items = text
            .lines()
            .find_map(|line| line.strip_prefix("// runtime: "))
            .unwrap_or_else(|| panic!("{name} names the items to check"));
        for item in items.split(',').map(str::trim) {
            let expected_path = dir.join(format!("{name}.{item}.mir"));
            let expected = fs::read_to_string(&expected_path)
                .unwrap_or_else(|_| panic!("{} exists", expected_path.display()));
            let actual = support::runtime_mir_of(&text, item);
            if actual.trim_end() != expected.trim_end() {
                failures.push(format!(
                    "{name}.{item}: expected\n{expected}\nfound\n{actual}"
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
