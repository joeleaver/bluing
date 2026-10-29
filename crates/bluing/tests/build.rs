//! The module the driver generates: for a crate without errors, its
//! functions other crates could use exported by their paths, which run;
//! none for a crate with errors, a lint's among them.

mod support;

use support::check_files;
use wasmi::{Engine, Linker, Module, Store, Val};

/// Calls `export` of `module` with `args`, giving its results.
fn call(module: &[u8], export: &str, args: &[Val], results: usize) -> Vec<Val> {
    let engine = Engine::default();
    let module = Module::new(&engine, module).expect("the module is valid");
    let mut store = Store::new(&engine, ());
    let instance = Linker::<()>::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .expect("the module instantiates");
    let func =
        (instance.get_func(&store, export)).unwrap_or_else(|| panic!("`{export}` is exported"));
    let mut outputs = vec![Val::I32(0); results];
    func.call(&mut store, args, &mut outputs)
        .expect("the call returns");
    outputs
}

#[test]
fn a_crate_without_errors_has_a_module_that_runs() {
    let checked = check_files(&[(
        "main.blu",
        "pub fn add(a: u32, b: u32) -> u32 { a + b }\n\
         pub mod text {\n\
             pub fn same(n: u8) -> bool { (if n == 0 { \"one\" } else { \"two\" }) == \"one\" }\n\
         }\n\
         fn private() -> u32 { 1 }\n",
    )]);
    let module = checked.module.expect("a module");
    let sum = call(&module, "add", &[Val::I32(2), Val::I32(40)], 1);
    assert!(matches!(sum[..], [Val::I32(42)]), "{sum:?}");
    let same = call(&module, "text::same", &[Val::I32(0)], 1);
    assert!(matches!(same[..], [Val::I32(1)]), "{same:?}");
    let different = call(&module, "text::same", &[Val::I32(1)], 1);
    assert!(matches!(different[..], [Val::I32(0)]), "{different:?}");
    let engine = Engine::default();
    let parsed = Module::new(&engine, &module[..]).expect("the module is valid");
    let mut exports: Vec<&str> = parsed.exports().map(|e| e.name()).collect();
    exports.sort();
    assert_eq!(exports, ["add", "memory", "text::same"]);
}

#[test]
fn a_crate_with_errors_has_no_module() {
    let mismatch = check_files(&[("main.blu", "pub fn f() -> u32 { true }\n")]);
    assert!(mismatch.module.is_none());
    // A lint denied by default, found after evaluation.
    let overflow = check_files(&[("main.blu", "pub fn f() -> u8 { 255u8 + 1 }\n")]);
    assert!(overflow.diagnostics.iter().any(|d| d.is_error()));
    assert!(overflow.module.is_none());
}
