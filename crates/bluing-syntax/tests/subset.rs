use bluing_base::{Code, FileId};
use bluing_syntax::{Options, parse};

fn codes(text: &str, options: &Options) -> Vec<Code> {
    parse(FileId(0), text, options)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

fn default_codes(text: &str) -> Vec<Code> {
    codes(text, &Options::default())
}

#[test]
fn ordinary_rust_is_accepted() {
    let text = r#"
        struct Enemy { hp: i32, name: String }

        impl Enemy {
            fn take_hit(&mut self, dmg: i32) -> bool {
                self.hp -= dmg;
                self.hp <= 0
            }
            fn name(&self) -> &str { &self.name }
        }

        async fn patrol(enemy: &mut Enemy) {
            let names: Vec<&str> = vec!["a", "b"].into_iter().collect();
            println!("{} {:?}", enemy.name(), names);
        }
    "#;
    assert_eq!(default_codes(text), []);
}

#[test]
fn syntax_errors_are_reported() {
    // The parser recovers and may report more than one error.
    let codes = default_codes("fn main( {}");
    assert!(!codes.is_empty() && codes.iter().all(|&c| c == Code::Syntax));
}

#[test]
fn every_form_of_unsafe_is_gated() {
    let text = r#"
        unsafe fn a() {}
        fn b() { unsafe {} }
        unsafe trait C {}
        unsafe impl C for () {}
        #[unsafe(no_mangle)] fn d() {}
        fn e() { vec![unsafe { 1 }]; }
    "#;
    // `no_mangle` is also outside the attribute allowlist.
    let expected = [
        Code::Unsafe,
        Code::Unsafe,
        Code::Unsafe,
        Code::Unsafe,
        Code::Attribute,
        Code::Unsafe,
        Code::Unsafe,
    ];
    assert_eq!(default_codes(text), expected);
}

#[test]
fn unsafe_is_accepted_when_allowed() {
    let options = Options {
        allow_unsafe: true,
        ..Options::default()
    };
    assert_eq!(codes("fn b() { unsafe {} }", &options), []);
}

#[test]
fn unsafe_in_strings_comments_and_raw_identifiers_is_not_flagged() {
    let text = r#"
        // unsafe
        fn r#unsafe() { let _ = "unsafe"; }
    "#;
    assert_eq!(default_codes(text), []);
}

#[test]
fn ffi_is_rejected_even_with_unsafe_allowed() {
    let options = Options {
        allow_unsafe: true,
        ..Options::default()
    };
    let text = r#"
        unsafe extern "C" { fn puts(s: *const u8) -> i32; }
        extern "C" fn callback() {}
        fn take(f: extern "C" fn()) {}
    "#;
    assert_eq!(codes(text, &options), [Code::Ffi; 3]);
}

#[test]
fn inline_asm_is_rejected() {
    let options = Options {
        allow_unsafe: true,
        ..Options::default()
    };
    let text = r#"
        fn f() { unsafe { core::arch::asm!("nop") } }
        std::arch::global_asm!("");
    "#;
    assert_eq!(codes(text, &options), [Code::InlineAsm; 2]);
}

#[test]
fn macro_rules_is_not_supported_yet() {
    assert_eq!(
        default_codes("macro_rules! m { () => {} }"),
        [Code::MacroRules]
    );
}

#[test]
fn diagnostics_are_in_source_order() {
    let text = "macro_rules! m { () => {} }\nfn b() { unsafe {} }\nextern \"C\" fn c() {}";
    assert_eq!(
        default_codes(text),
        [Code::MacroRules, Code::Unsafe, Code::Ffi]
    );
}

/// `std` imports functions with `unsafe extern "C"` blocks, which only
/// library mode allows; scripts keep the FFI error.
#[test]
fn import_blocks_require_library_mode() {
    let library = Options {
        library: true,
        ..Options::default()
    };
    let block = r#"
        #[link(wasm_import_module = "wasi_snapshot_preview1")]
        unsafe extern "C" { fn proc_exit(rval: u32) -> !; safe fn get() -> u8; }
    "#;
    assert_eq!(codes(block, &library), []);
    let allow_unsafe = Options {
        allow_unsafe: true,
        ..Options::default()
    };
    assert_eq!(codes(block, &allow_unsafe), [Code::Attribute, Code::Ffi]);
    // Only `unsafe extern "C"` blocks of functions without generics or
    // bodies, and only `#[link(wasm_import_module = "...")]`.
    assert_eq!(codes(r#"extern "C" { fn f(); }"#, &library), [Code::Ffi]);
    assert_eq!(
        codes(r#"unsafe extern "Rust" { fn f(); }"#, &library),
        [Code::Ffi]
    );
    assert_eq!(
        codes(r#"unsafe extern "C" { static X: u8; }"#, &library),
        [Code::Ffi]
    );
    assert_eq!(
        codes(r#"unsafe extern "C" { fn f<T>(); }"#, &library),
        [Code::Ffi]
    );
    assert_eq!(
        codes(
            r#"#[link(name = "c")] unsafe extern "C" { fn f(); }"#,
            &library
        ),
        [Code::Attribute]
    );
    assert_eq!(
        codes(r#"#[link(wasm_import_module = "m")] fn f() {}"#, &library),
        [Code::Attribute]
    );
    // Functions and function pointer types of other ABIs stay out.
    assert_eq!(codes(r#"extern "C" fn f() {}"#, &library), [Code::Ffi]);
    assert_eq!(codes(r#"type F = extern "C" fn();"#, &library), [Code::Ffi]);
}
