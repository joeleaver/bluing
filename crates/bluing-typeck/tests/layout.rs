//! Checks layouts against rustc's: each program in `tests/layout` lays out
//! its public type aliases, which must print as `NAME.layout` holds them:
//! rustc's layouts of the same aliases, as `layout/rustc-layout.py` prints
//! them.

mod support;

use std::fs;
use std::path::Path;

use bluing_typeck::BodyEnv;

#[test]
fn layouts_are_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/layout");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/layout")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let name = program.file_stem().expect("a name").to_string_lossy();
        let expected_path = dir.join(format!("{name}.layout"));
        let expected = fs::read_to_string(&expected_path).unwrap_or_default();
        let actual = layouts(&text);
        if actual.trim_end() != expected.trim_end() {
            failures.push(format!(
                "{name}: layouts differ from {}:\n{actual}",
                expected_path.display()
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

/// `== NAME` and the layout of each public type alias, in order.
fn layouts(text: &str) -> String {
    let mut out = String::new();
    support::with_cx(text, |cx, analysis, root| {
        let mut aliases: Vec<_> = analysis
            .hir
            .type_aliases
            .iter()
            .filter(|(_, alias)| alias.loc.file == analysis.hir.modules[root].file)
            .map(|(id, alias)| (alias.loc.range.start(), id, alias.name.to_string()))
            .collect();
        aliases.sort();
        let mut env = BodyEnv::for_module(cx, root);
        for (_, id, name) in aliases {
            let ty = cx.alias_ty(id);
            let layout = match env.layout_of(cx, &mut support::NoConstants, ty) {
                Ok(layout) => bluing_ty::layout::print_layout(&layout),
                Err(error) => format!("{error:?}"),
            };
            out.push_str(&format!("== {name}\n{layout}\n"));
        }
    });
    out
}
