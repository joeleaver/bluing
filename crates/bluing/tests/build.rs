//! The module the driver generates: for a library without errors, its
//! functions other crates could use exported by their paths, which run;
//! for an executable, WASI's `_start` (`tests/scripts.rs` runs them);
//! none for a crate with errors, a lint's among them.

mod support;

use bluing::{CrateType, Options};
use support::{check_files, check_files_with};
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

#[test]
fn an_executable_exports_its_start_and_memory() {
    let options = Options {
        crate_type: CrateType::Bin,
        ..Options::default()
    };
    let exports_and_imports = |text: &str| {
        let checked = check_files_with(&[("main.blu", text)], &options);
        let module = checked.module.expect("a module");
        let engine = Engine::default();
        let parsed = Module::new(&engine, &module[..]).expect("the module is valid");
        let mut exports: Vec<String> = parsed.exports().map(|e| e.name().to_owned()).collect();
        exports.sort();
        let imports: Vec<String> = (parsed.imports())
            .map(|i| format!("{}::{}", i.module(), i.name()))
            .collect();
        (exports, imports)
    };
    // Its public functions are not exported. `lang_start` ends the
    // process when `main`'s status is not 0, so `proc_exit` is imported.
    let (exports, imports) = exports_and_imports("pub fn f() -> u8 { 1 }\nfn main() {}\n");
    assert_eq!(exports, ["_start", "memory"]);
    assert_eq!(imports, ["wasi_snapshot_preview1::proc_exit"]);
    // A library imports what it uses only.
    let library = check_files(&[("main.blu", "pub fn f() -> u8 { 1 }\n")]);
    let module = library.module.expect("a module");
    let parsed = Module::new(&Engine::default(), &module[..]).expect("the module is valid");
    assert_eq!(parsed.imports().count(), 0);
    // Without `main`, no module.
    let checked = check_files_with(&[("main.blu", "pub fn f() {}\n")], &options);
    assert!(checked.module.is_none());
}
