//! The functions of `extern` blocks, which only `std` writes (library
//! mode): their wasm import module, and signatures of the C ABI, unsafe
//! unless marked `safe`, whose types must be scalars.

use bluing_base::Code;
use bluing_hir::{CrateData, CrateGraph, CrateKind, MemoryProvider, Name, VfsPath};
use bluing_ty::ty::{Abi, TyKind};

#[test]
fn imported_functions_have_the_c_abi() {
    let text = r#"
        pub struct S;
        #[link(wasm_import_module = "m")]
        unsafe extern "C" {
            pub fn exits(code: u32, p: *const u8) -> !;
            pub safe fn gives() -> f64;
            pub fn takes(s: S);
        }
        unsafe extern "C" {
            pub fn plain(b: bool, c: char) -> i64;
        }
    "#;
    let mut provider = MemoryProvider::new();
    provider.insert(VfsPath::new("/lib/lib.blu"), text);
    let mut graph = CrateGraph::new();
    graph.add(CrateData {
        name: Name::new("lib"),
        root: VfsPath::new("/lib/lib.blu"),
        kind: CrateKind::Library,
        deps: Vec::new(),
    });
    let analysis = bluing_hir::analyze(&graph, &provider).expect("the root exists");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let codes: Vec<Code> = cx.diagnostics.iter().map(|d| d.code).collect();
    // `takes` takes a struct.
    assert_eq!(codes, [Code::Ffi]);
    let function = |name: &str| {
        (analysis.hir.functions.iter())
            .find(|(_, f)| f.name.as_str() == name)
            .map(|(id, f)| (id, f.foreign.clone().expect("foreign").module))
            .expect("the function")
    };
    let (exits, module) = function("exits");
    assert_eq!(module, "m");
    // Without `#[link]`, rustc imports from `env`.
    assert_eq!(function("plain").1, "env");
    let sig = cx.items.fn_sigs[exits];
    assert_eq!((sig.abi, sig.is_unsafe), (Abi::C, true));
    let pointer = cx.interner.intern(TyKind::FnPtr(sig));
    assert_eq!(
        cx.display(pointer, None),
        "unsafe extern \"C\" fn(u32, *const u8) -> !"
    );
    let gives = cx.items.fn_sigs[function("gives").0];
    assert_eq!((gives.abi, gives.is_unsafe), (Abi::C, false));
}
