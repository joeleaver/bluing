//! Checks function ABIs against rustc's: each program in `tests/abi` has
//! the pass mode of each of its public functions' arguments and result in
//! `NAME.abi`, which `abi/rustc-abi.py` makes from rustc's
//! `#[rustc_abi(debug)]`.

mod support;

use std::fs;
use std::path::Path;

use bluing_codegen::abi::{PassMode, fn_abi_of_instance};
use bluing_hir::hir::Container;
use bluing_mir::mono::instance::Instance;
use bluing_ty::ty::CallableId;

#[test]
fn abis_are_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/abi");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/abi")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let expected = fs::read_to_string(program.with_extension("abi")).unwrap_or_default();
        let actual = abis(&text);
        if actual.trim_end() != expected.trim_end() {
            let name = program.file_stem().expect("a name").to_string_lossy();
            failures.push(format!("{name}: expected\n{expected}\nfound\n{actual}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// `== NAME`, then `ret:` and `argN:` with their pass modes, for each free
/// function of the script, in order.
fn abis(text: &str) -> String {
    support::with_evaluator(text, |ev, analysis, script| {
        let hir = &analysis.hir;
        let mut functions: Vec<_> = (hir.functions.iter())
            .filter(|(_, f)| match f.container {
                Container::Module(module) => hir.modules[module].krate == script,
                _ => false,
            })
            .map(|(id, f)| (f.loc.range.start(), id, f.name.to_string()))
            .collect();
        functions.sort();
        let mut out = String::new();
        for (_, id, name) in functions {
            let substs = ev.cx.interner.substs(Vec::new());
            let abi = fn_abi_of_instance(ev, Instance::mono(CallableId::Fn(id), substs))
                .expect("the signature lays out");
            out.push_str(&format!("== {name}\nret: {}\n", show(abi.ret.mode)));
            for (index, arg) in abi.args.iter().enumerate() {
                out.push_str(&format!("arg{index}: {}\n", show(arg.mode)));
            }
        }
        out
    })
}

fn show(mode: PassMode) -> String {
    match mode {
        PassMode::Ignore => "Ignore".to_owned(),
        PassMode::Direct { zext: true } => "Direct(zext)".to_owned(),
        PassMode::Direct { zext: false } => "Direct".to_owned(),
        PassMode::Pair => "Pair".to_owned(),
        PassMode::Cast { size } => format!("Cast({size})"),
        PassMode::Indirect => "Indirect".to_owned(),
    }
}
