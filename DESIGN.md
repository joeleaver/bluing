# Bluing design

## Goals

1. **A strict subset of Rust.** Every program Bluing accepts is accepted by
   stable rustc and behaves the same. Knowledge, tooling and LLM fluency in
   Rust transfer without change.
2. **A scripting language, not a Rust competitor.** Fast compiles, small
   download, embeddable. Low-level features are dropped when they cost more
   than they give a script author.
3. **Runs anywhere wasm runs.** The compiler itself is a wasm module that can
   run in a browser tab; its output is wasm that the host's JIT optimizes.
4. **Safe by construction.** Scripts run in a wasm sandbox; on top of that,
   ordinary scripts cannot use `unsafe`.

## The subset rule

> Every valid Bluing program is a valid Rust program and means the same thing.

Consequences:

- **rustc is the test oracle.** Conformance tests compile each program with
  both Bluing and rustc and compare the result. Bluing must reject what rustc
  rejects, and should accept what rustc accepts within the supported subset.
  The oracle's rustc is pinned in `rust-toolchain.toml` (CI installs it from
  there), so a new stable release cannot turn a fixture red on its own. Adopt
  a newer Rust deliberately, in one change that bumps the pin and updates the
  fixtures it disagrees with.
- For tests that use `unsafe`, **Miri** is the oracle: the rule only covers
  programs without undefined behavior.
- **Borrow checking targets NLL, not Polonius.** Stable rustc uses NLL
  (RFC 2094). Accepting programs only Polonius accepts would break the rule.
- Scripts can be compiled natively with rustc for release builds, against a
  native implementation of the host API.
- No syntax or semantics of our own. Where Bluing needs configuration (for
  example the `unsafe` opt-in), it goes in package metadata, not in source.

## Feature scope

| Area | Status |
|---|---|
| Structs, enums, `impl`, `match`, patterns, modules | In |
| Traits, generics (monomorphized), `impl Trait` | In |
| References, lifetimes, elision, variance, full NLL borrow checking | In |
| Closures with capture inference (RFC 2229), `Fn(&T)` bounds | In |
| `dyn Trait` | In |
| `async fn`, `async` blocks and closures, async fn in traits | In |
| `unsafe`, raw pointers, `MaybeUninit`, unions | Gated: per-package opt-in |
| `macro_rules!` | Not yet |
| Const generics: `const N: usize` parameters and arguments | In |
| Generic associated types | Not yet |
| Explicit `for<'a>` HRTBs beyond closure bounds, specialization | Out for now |
| Threads, `Send`/`Sync`, atomics | Out |
| FFI (`extern`), inline assembly, `repr` beyond `C`/`transparent` | Out, permanently (`std` imports WASI with `extern` blocks, as Rust's does) |
| Proc macros, `build.rs`, crates.io dependencies | Out |

Built-in derives (`Debug`, `Clone`, `Copy`, `PartialEq`, `Eq`, `PartialOrd`,
`Ord`, `Hash`, `Default`) and built-in macros (`println!`, `format!`,
`vec!`, `assert!` and friends) are handled by the compiler.

## `unsafe`

The compiler supports `unsafe` fully. Bluing's standard library (`Vec`,
`String`, `Rc`, `RefCell`, `Pin`, iterators, ...) is written in Bluing using it,
the same way Rust's is.

Scripts cannot use `unsafe` unless their package opts in: the default behaves
as if every script had `#![forbid(unsafe_code)]`. Users never need `unsafe`
for their own types; structs, enums, trees (`Box`), shared graphs
(`Rc<RefCell<T>>`) and index-based structures are all safe Rust. The opt-in
is per package so a vetted helper library can use `unsafe` internally while
the scripts calling it stay safe.

Keeping `unsafe` off by default keeps scripts deterministic and safe to
hot-reload. With it on, the wasm sandbox still protects the host: undefined
behavior can only corrupt the script's own memory.

Supporting `unsafe` fixes these runtime decisions:

- Values live in **wasm linear memory**, not WasmGC; pointers are offsets.
- `repr(Rust)` layout is ours to choose, but `repr(C)`, `repr(transparent)`,
  `size_of`/`align_of` and Rust's guaranteed niches (`Option<&T>`,
  `Option<Box<T>>`, `Option<NonNull<T>>` are pointer-sized) are honored.
- Host APIs take handles or bounds-checked slices, never raw pointers they
  trust.

## Async

`async` is in; threads are out. The host (for example a game engine) owns a
single-threaded executor that polls ready tasks in a fixed order each tick,
so execution is deterministic. Scripts use the real `Future`, `Poll`,
`Context` and `Waker` types; host async functions (`next_frame()`,
`sleep(secs)`, I/O) are declared in a Rust crate so scripts still compile
natively.

The compiler lowers `async` to state machines, as rustc does: locals live
across an `.await` move into the future's state, borrows held across an
`.await` make it self-referential (hence `Pin`), and dropping a pending
future drops exactly the live state. Wasm stack switching was rejected
because it gives fibers, not Rust's lazy, poll-based, cancel-by-drop futures.

## Hosts: browser and native desktop

Bluing runs in two kinds of host: the browser and native desktop apps.
**Both run the same wasm.** There is one compiler and one backend, and wasm is
its only output format.

| | Browser | Native desktop |
|---|---|---|
| Compiler | `bluing` library built for wasm32, run in a web worker | The same library, built natively and linked into the app |
| Runs scripts with | The browser's own wasm engine (`WebAssembly.instantiate`) | An embedded wasm runtime: **wasmtime** (Cranelift JIT) by default, **wasmi** (interpreter) where JIT is unavailable or binary size matters |
| Host API | JS glue generated from the host binding description | Rust host functions registered with the runtime |

Why one output format instead of a native backend as well:

- **Same semantics everywhere.** A script can't behave differently on desktop
  and in the browser, which matters for determinism and collaboration.
- **One backend to write and test.** A second backend (native code through
  Cranelift, or a bytecode VM) would double the codegen and conformance work.
- **The sandbox comes for free on desktop too.** wasmtime provides fuel limits,
  memory caps and capability-scoped imports, the same isolation as the browser.
- **Platforms without JIT** (for example iOS) use wasmi, which runs the same
  modules more slowly.

Requirements this puts on the runtime: NaN canonicalization on (wasmtime has a
setting for it) so float results match across hosts, and async host calls
(wasmtime supports them) so the engine's executor works the same way natively.

A native release build through rustc stays available as an option, since
scripts are valid Rust, but the normal path on every host is compile to wasm
and run it.

**A script is a WASI preview 1 command** (decided 2026-10-29, milestone 4,
part 5): its module exports `_start` and `memory`, as rustc's
`wasm32-wasip1` binaries do, and imports from `wasi_snapshot_preview1`
only the functions its `std` calls use (`proc_exit` for
`std::process::exit`; `fd_write` when printing comes with `fmt`). WASI
gives the process-level part of the host interface a standard shape that
rustc's own `wasm32-wasip1` output shares, so the rustc oracle runs the
same program on the same host and compares exit statuses and output. The
browser host provides the few functions as JS; the native host and `blu
run` provide them on the runtime (`bluing-wasi`). Capabilities of the
script's own (game, editor) host API stay milestone 9's host bindings.

## Pipeline

```
source ─ parse ─ name resolution ─ type check (with region variables) ─ MIR ─┬─ borrow check
                                                                             └─ wasm codegen
```

- **Parsing** uses rust-analyzer's parser (`ra_ap_syntax`): lossless and
  error-tolerant, which suits an editor. It builds for `wasm32-unknown-unknown`.
- **Everything after parsing is our own.** rust-analyzer's type inference
  largely erases lifetimes, so it can't feed a borrow checker; rustc's
  `rustc_borrowck` is tied to rustc's internals and can't be vendored.
- **Borrow checking is a pure analysis pass.** Lifetimes never change
  generated code, so codegen does not depend on it and both can be developed
  in parallel. `polonius-engine`'s fact model and a-mir-formality are useful
  references; the target behavior is NLL.
- **Codegen** lowers MIR to wasm directly: a stackifier turns the control-flow
  graph into wasm's structured blocks, and the compiler writes the final
  module itself, so there is no linker step.

## Crates

| Crate | Role |
|---|---|
| `bluing-base` | File ids, diagnostics and their codes, line/column mapping |
| `bluing-syntax` | Parsing and subset checking |
| `bluing-hir` | Module tree, item lowering (HIR), name resolution, body lowering |
| `bluing-ty` | Types, generics, item signatures and impl checks |
| `bluing-typeck` | Type inference and checking of bodies |
| `bluing-mir` | THIR, MIR and building MIR from typed bodies, constant evaluation, the analyses before code generation |
| `bluing-codegen` | WebAssembly code generation: ABIs, linear memory, the module encoder |
| `bluing-wasi` | The WASI preview 1 functions scripts import, on wasmi (`blu run`, tests) |
| `bluing-std` | Bluing's standard library sources, embedded in the compiler |
| `bluing` | The compiler driver: runs every phase on a script crate |
| `bluing-cli` | The `blu` command |

## Files, crates and the standard library

- Source files use the `.blu` extension. `mod foo;` follows Rust's rules with
  `.blu` in place of `.rs`: from a crate root or `mod.blu` file it loads
  `foo.blu` or `foo/mod.blu`; from `bar.blu` it loads `bar/foo.blu` or
  `bar/foo/mod.blu`. Finding both is an error, as in rustc. The extension is
  packaging, not meaning: the rustc oracle copies a crate to `.rs` files and
  compiles it unchanged.
- The compiler reads files through a `SourceProvider` trait, so the browser
  host supplies them from memory and the desktop host from disk.
- A script package is one crate. Its only dependency is `std`, which is the
  only name in the extern prelude. Paths through `core::` or `alloc::` are not
  supported yet; they will become re-export crates of `std`.
- `std` is written in Bluing and compiled from embedded source in **library
  mode**: `unsafe` is allowed, `#[lang = "..."]` attributes mark the items the
  compiler must know about (`Sized`, `Copy`, `Option`, ...), and there is no
  implicit prelude. This mirrors how Rust's own standard library is built with
  unstable features its users cannot use.
- `std`'s module paths mirror Rust's exactly (`std::option::Option`,
  `std::marker::Copy`, `std::prelude::rust_2024`), so the same script compiles
  against both, and the rustc oracle can test paths into `std`.
- `std` only contains complete, real definitions. Types that need machinery
  from later milestones (`String`, `Vec`, `Box` need generics checking, the
  allocator and `unsafe` codegen) arrive with that machinery, and until then
  scripts and examples cannot name them.
- Until the standard library of milestone 6, a method or associated item not
  found on a primitive type or one of `std`'s types, and an unsatisfied
  bound of a `std` trait on `str`, a slice or a function pointer (which
  `std` does not implement its traits for yet), are reported as not
  supported yet, since the real library may have them. The exceptions,
  brought forward for constants in patterns (milestone 4, step 7.3.3),
  are `PartialEq` and `Eq` for `str` and slices (`cmp/slices.blu`, as
  core writes them: slices element by element, `str` as its bytes); the
  other comparisons (`PartialEq` between arrays and slices, `PartialOrd`,
  `Ord`) and the rest of `str` and slices still wait for milestone 6.
- Impls that Rust's core writes with macros (operators and comparisons for
  primitives, tuples, arrays, references) are generated as Bluing source by
  `bluing-std`'s build script, until Bluing has `macro_rules!`.
- Compiler intrinsics are `std` functions marked with `#[lang]` and written
  without a body; code generation provides them. So far: `panic`, which
  `std` keeps private (`Ord::clamp` uses it), and `abort`
  (`process::abort`), both `unreachable`.
- What the host provides, `std` imports with `unsafe extern "C"` blocks
  (library mode only; scripts cannot write `extern`): WASI preview 1's
  functions (`sys.blu`), each a wasm import of the modules that use it.
- An executable's `main` runs through `rt::lang_start` (`#[lang =
  "start"]`), with `process::Termination` (`#[lang = "termination"]`).
- Scripts trust `std`, as rustc trusts its precompiled library: checking a
  script checks the script's items, impls (with coherence against `std`'s)
  and bodies. `std` itself is checked, items and bodies, by a test.

## Name resolution

Name resolution follows rustc's 2024-edition behavior.

- **Namespaces.** Types (modules, structs, enums, unions, traits, type aliases,
  enum variants) and values (functions, constants, statics, tuple and unit
  struct constructors, tuple and unit variants). Macros only exist as
  compiler built-ins for now.
- **Unqualified names** are looked up in this order: generic parameters of the
  enclosing items (innermost first), `Self`, the module's items and explicit
  imports, its glob imports, the extern prelude (`std`), the standard prelude
  (`std::prelude::rust_2024`), and finally primitive types. An item named like
  a primitive (`struct u8;`) shadows the primitive.
- **Imports** (`use`) are resolved to a fixed point. A lookup is only trusted
  once it is *determinate*: it is undetermined while the module still has an
  unresolved single import that could bind the name, or a glob import whose
  source module could still gain names. When no import makes progress, the
  remaining ones are reported as errors.
- **Glob imports** have lower priority than items and explicit imports. Two
  globs providing the same name for different definitions is an error only
  where the name is used.
- **Duplicate definitions** of a name in one namespace of a module, and
  explicit imports that collide with items or with each other, are errors.
- **Uniform paths.** The first segment of a `use` path is looked up through
  the same scopes as any other path, so `use Option::Some;` and
  `use u8 as Byte;` work. Items and explicit imports shadow the outer scopes
  (extern prelude, standard prelude, primitives). A name that only a glob
  import provides is ambiguous in a `use` path if an outer scope also has it;
  in other paths the glob shadows the outer scope. A leading `::` means an
  extern crate. (Each rule here was checked against rustc 1.98.)
- **Visibility.** `pub`, `pub(crate)`, `pub(super)`, `pub(self)` and
  `pub(in path)` (an ancestor module); private means visible in the defining
  module and its descendants. Every path segment after the first must be
  visible from where the path is written. A single import may not re-export
  a name more widely than the name itself is visible; a glob import re-exports
  each name at the narrower of the two visibilities.
- **Associated paths** such as `T::Item`, `Self::Output` or `<T as Trait>::X`
  are resolved as far as the module system can go; the rest is left as a
  partial resolution for type checking.

## Lints and attributes

rustc reports some problems as lints, whose level attributes change: an
`#[allow(...)]` makes rustc accept what it would reject. Bluing reports
the lints it implements (`bluing_base::lint::Lint`) as diagnostics with a
lint, and applies their levels last (`bluing_hir::lint`), as rustc does:

- **Levels.** `allow`, `expect`, `warn`, `deny` and `forbid`, in
  attributes on items, statements, expressions where attributes are
  allowed, match arms, parameters and field patterns, and as inner
  attributes of the crate, modules and function bodies. The nearest
  attribute decides, the later of two on one node; a lint at `warn`
  follows `allow`, `expect`, `deny` or `forbid` of the `warnings` group;
  changing the level of a forbidden lint is an error (E0453), but `deny`,
  which changes nothing. A lint at `warn` is a warning (the only kind of
  diagnostic that is not an error), and an expectation of a lint Bluing
  implements that nothing fulfilled warns (`unfulfilled_lint_expectations`),
  when there are no errors.
- **Where.** A lint's level is found from its position: attributes only go
  on a node's own syntax, so the innermost node with lint level attributes
  around the lint decides, then the nodes around that; a module file is
  inside its `mod` declaration, and a derive's impl beside its item. That
  is rustc's walk up the HIR. The lints rustc's lexer reports
  (`text_direction_codepoint_in_comment` and `_in_literal`) only take the
  crate's own levels, as in rustc.
- **What Bluing does not check.** `allow`, `warn` and `expect` of other
  lints change nothing Bluing reports. `deny` and `forbid` of them (of any
  group, as each holds lints Bluing does not check, or of names that are
  not lints) would make rustc reject code Bluing accepts, so they are not
  supported yet; so is an `expect` of such a lint where unfulfilled
  expectations are denied. Lints of tools rustc does not run
  (`clippy::...`) are ignored, as rustc ignores them; other tools are an
  error (E0710), and malformed lint attributes too (E0452).
- **The deny-by-default lints.** Bluing checks those its subset can
  trigger: `ambiguous_associated_items`, `bindings_with_variant_name`,
  `deref_nullptr`, `ill_formed_attribute_input`,
  `invalid_reference_casting`, `invalid_type_param_default`,
  `overflowing_literals`, `patterns_in_fns_without_body`,
  `static_mut_refs`, `uninhabited_static`, and the two
  `text_direction_codepoint` lints. Constant evaluation brings
  `arithmetic_overflow`, `unconditional_panic` and
  `long_running_const_eval` (milestone 4, part 3); borrow checking the
  warn-by-default `unused_mut` (milestone 5, part 1.4). Those about the
  standard library's functions
  (`dangerous_implicit_autorefs` through methods, `enum_intrinsics_non_enums`,
  `invalid_atomic_ordering`, `invalid_from_utf8_unchecked`,
  `invalid_null_arguments`, `let_underscore_lock`, `mutable_transmutes`,
  `undropped_manually_drops`) come with them in milestone 6. The rest are
  about what Bluing leaves out (macros, inline assembly, `cfg`, `extern`,
  crate attributes, unstable features). `ambiguous_glob_imports` fires
  where two glob imports give one item different visibilities, which no
  single-crate script tried so far triggers; glob ambiguities Bluing
  finds are errors, as rustc's.

Attributes are where rustc accepts them, with the input it accepts:

- **Positions.** Attributes on expressions are unstable but on an
  expression that is a whole statement, a block's tail, or an argument or
  element of a tuple or array (and inner attributes only in function
  bodies); doc comments count as attributes.
- **Targets.** Each allowed attribute has rustc's targets: `#[inline]` on
  functions (where rustc only warns, on fields, constants and arms, it is
  accepted), `repr` on structs and enums, `deprecated` not on trait impls
  and their methods, only lint levels on parameters, and so on.
- **Input.** `inline` takes `always` or `never` (`#[inline = ..]` is the
  `ill_formed_attribute_input` lint), `must_use` and `deprecated` a string,
  `deprecated(...)` `since` and `note` strings, and `repr(transparent)`
  no other hint (E0692). `doc = ..`, `doc(hidden)`, `doc(inline)` and
  `doc(no_inline)` are supported; rustc's unstable `doc(...)` forms are
  errors, and its other ones (which it checks in detail) not supported yet.

## Milestone 2 scope

Milestone 2 lowers every item to HIR and resolves every path in item
signatures: field types, function parameters and return types, `impl` headers,
trait references, bounds, `where` clauses, type aliases, and the types of
constants and statics. Lifetimes in signatures resolve to declared parameters,
`'static`, or `'_`. It also reports what Rust rejects at the level of names:
unresolved, private and ambiguous names, duplicate definitions (items,
imports, variants, fields, associated items, generic parameters, including
ones that shadow the enclosing trait's or impl's), invalid visibilities and
re-exports, paths of the wrong kind (a struct used as a trait, a variant or
module used as a type, a trait used as a type without `dyn`), and items that
need a body but have none.

Function bodies and initializer expressions are kept as syntax pointers and
resolved in milestone 3. So are the signature checks that need the meaning of
types rather than just names: generic argument counts, lifetime elision rules
(for example a reference without a lifetime in a struct field), where
`impl Trait` and `_` may appear, and whether a trait can be used as `dyn`.

Constructs the compiler does not handle yet produce an explicit "not supported
yet" error instead of being skipped:

- items inside function bodies and other blocks
- `#[cfg]`, `#[cfg_attr]` and `#[path]`
- macro calls in item position
- unions
- generic associated types
- explicit `for<'a>` binders and `use<..>` bounds

Attributes follow an allowlist: inert attributes (`allow`, `warn`, `deny`,
`forbid`, `expect`, `doc`, `inline`, `cold`, `must_use`, `deprecated`, and
`rustfmt::` / `clippy::` tool attributes), the built-in derives, and
`repr(C)` / `repr(transparent)`. Anything else is an error, so an attribute is
never silently ignored.

## Milestone 3: type checking

Milestone 3 is split into parts. Each part is complete for what it covers.
From the first part on, function bodies are checked, and any construct in a
body that the type checker does not handle yet is reported as "not supported
yet" rather than accepted unchecked.

- **3a: bodies and monomorphic types.** *(done)*
  - Function bodies and constant initializers are lowered to body HIR
    (expressions, statements, patterns) with every name resolved: local
    variables and their scopes, loop labels, and item paths in both
    namespaces.
  - Types get an interned representation. Signatures are lowered from HIR
    types, with the checks that need them: generic argument counts, lifetime
    elision, and where `impl Trait` and `_` may appear.
  - Type inference for code that does not instantiate generic items:
    literals (with integer and float literal inference and fallback), local
    variables, `let` with or without annotations, blocks, `if`, `loop` and
    `while` with labels, `break` (with values) and `continue`, `return`, calls
    to functions and to tuple-struct and variant constructors, struct
    literals, field access, tuples, arrays and indexing, references and
    dereferencing, the arithmetic, comparison, logical and bitwise operators
    on primitive types, assignment and compound assignment, inherent method
    calls with automatic referencing and dereferencing, irrefutable binding
    patterns in `let` and parameters (names, `_`, tuples, structs), and the
    coercion of the never type `!` (from `return`, `break`, `loop {}`, ...)
    to any type.
  - Checks that rustc makes on that code: literals that do not fit their
    type (`overflowing_literals`), `unsafe` operations outside `unsafe`
    blocks and functions (mutable statics, raw pointer dereferences,
    `unsafe` calls), references to mutable statics (`static_mut_refs`),
    duplicate items across inherent impls, and values without a size known
    at compile time.
  - Where code needs something from a later part (instantiating a generic
    item, a trait method, an operator on a non-primitive type, a coercion
    of 3d, a method of a primitive type from `std`), it is reported as not
    supported yet, never as an error the program does not have.
- **3b: patterns and `match`.** *(done)*
  - Every pattern kind: bindings with `ref`, `mut` and `@`, wildcards,
    tuples, structs and tuple structs (and variants) with `..`, unit
    structs, unit variants and constants by name or path, literals
    (including negative numbers and byte strings, which also match slices),
    ranges (`a..=b`, `a..b`, `a..`, `..=b`, `..b`) of integers, `char`s and
    floats, `&` and `&mut`, slices with `..` or `rest @ ..` against arrays
    and slices, and or-patterns at any depth. Alternatives of an or-pattern
    bind the same names to the same locals, with the same binding mode and
    type.
  - Rust 2024's default binding modes: patterns dereference references
    implicitly and bindings below them bind by reference, and writing `mut`,
    `ref`, `&` or `&mut` where the default mode is by reference is an error.
  - `match` with guards, `if let`, `while let` and let chains (`&&` between
    `let`s and conditions) in `if`, `while` and guards, `let ... else` (the
    `else` block must diverge), and destructuring assignments, lowered as
    rustc does to a `let` with fresh locals followed by assignments.
  - Type-relative variant paths (`Self::Variant`, `Alias::Variant`) in
    expressions, struct literals and patterns.
  - Exhaustiveness of `match` and refutability of `let`, parameters and
    destructuring assignments (on THIR since milestone 4, step 7.3.1, as
    rustc's `check_match`), with rustc's usefulness algorithm and
    witnesses in its messages: integer and `char` ranges (`usize` and
    `isize` count as unbounded, so only `0..` covers `usize`), slices of
    every length, and empty types (`!`, enums without variants, structs with
    an empty field visible from the match), whose arms may be left out
    unless the value is behind a reference.
  - Type checking records each binding's mode, the references each pattern
    dereferences implicitly, and the struct or variant each pattern and
    struct literal names, for MIR building.
  - Not supported yet: patterns of generic types such as `Option` (3c);
    associated constants of primitive types such as
    `i8::MIN` (the standard library, milestone 6). rustc's warnings
    (`unreachable_patterns`, `irrefutable_let_patterns`) are not reported.
- **3c: generics and traits.** *(done)* Instantiating generic items with inference,
  trait bounds and a trait solver, trait methods and associated items,
  operator traits, `Copy`, `Clone`, `Sized`, and the built-in derives. In
  four parts, each complete for what it covers:
  1. *(done)* Bounds and where clauses as predicates, a trait solver
     (impls, where clauses and supertraits, built-in impls), generic items
     instantiated with inference and their bounds checked, `Sized`, and
     well-formedness of the types in signatures and bodies.
     - Predicates: inline bounds, where clauses and supertraits; type
       parameters are `Sized` unless relaxed, and `?` only relaxes `Sized`
       on the item's own parameters.
     - The solver (in `bluing-typeck`, as it needs inference) proves
       `T: Trait` from where clauses (elaborated with supertraits), impls
       and built-in impls: `Sized` for every type of known size, `Copy` and
       `Clone` for tuples, arrays and function types. The standard library
       implements `Copy` and `Clone` for primitives, shared references and
       raw pointers, as Rust's does. Candidates are evaluated in snapshots
       so only those that can apply remain; one is selected, a where clause
       wins over impls, and an obligation on an unknown type waits. An
       integer literal takes the type of the only impl that can apply, or
       falls back to `i32`. Obligations still ambiguous at the end need
       type annotations.
     - Generic functions, structs, enums, type aliases and inherent impls
       are instantiated with inference variables (types and constants) or
       explicit arguments (`f::<u8>`, `Option::<u8>::None`, `None::<u8>`),
       in calls, constructors, struct literals, patterns, type-relative
       paths and method calls; an inherent impl applies when its self type
       unifies with the type. Their bounds are required where they are used.
     - Well-formedness: the types in item signatures, fields, impl headers,
       where clauses and bodies satisfy the bounds of what they name; all
       fields but a struct's last are sized; an impl satisfies its trait's
       supertraits and where clauses; defaults satisfy the bounds on their
       parameters; and a non-`mut` static has no raw pointer in its type
       (Rust requires `Sync`, which nothing else Bluing has so far lacks).
     - Results record the generic arguments of method calls and of
       associated constants.
  2. *(done)* Traits: trait methods and associated functions, constants
     and types (with normalization), default methods, the checks on trait
     impls (missing and extra items, signatures), and coherence (orphan
     rules, overlapping impls).
     - Associated types: `T::Item` (through the bounds written on `T`, as
       rustc looks them up), `Self::Item` in traits and trait impls, and
       `<T as Trait>::Item`; bounds `Trait<Item = U>` and
       `Trait<Item: Bound>`; bounds on declarations (`type Item: Copy;`,
       `Sized` unless relaxed), which `T: Trait` implies. A projection
       normalizes to the impl's type, to what a where clause says, or stays
       rigid for a parameter; one whose `Self` is not known yet becomes an
       inference variable that a projection obligation decides.
     - Trait methods by method call: at each step of autoderef and
       autoref, inherent methods first, then methods of the traits in
       scope (defined, imported, glob-imported, `use Trait as _`, the
       prelude) and of the bounds of a parameter; several applicable traits
       are ambiguous. By path: `Trait::f` (its `Self` inferred),
       `<T as Trait>::f`, `T::f` and `Self::f` through bounds, and
       `Type::f` through traits in scope when no inherent impl has it.
       Associated constants the same way. Default methods are checked
       with `Self: Trait` assumed.
     - Impls against their traits: missing items without defaults, items
       the trait lacks or of another kind, `self` and parameter counts,
       generic parameter counts, types (with the impl's `Self` and
       arguments, normalized), stricter bounds, constants' types, and
       `unsafe` on exactly the impls of `unsafe` traits.
     - Coherence: the orphan rules of RFC 2451; no impls of `Sized`;
       `Copy` only for types whose fields are all `Copy`; no two impls of
       a trait that could apply to the same types (checked as rustc does,
       where an obligation another crate could make hold, such as
       `Option<String>: Copy`, may hold); inherent impls of overlapping
       types may not define the same name.
     - The standard library adds `Clone` and `Copy` for `Option` and
       `Result`, as Rust's has.
     - Not supported yet: impl methods whose lifetimes differ from the
       trait's other than by renaming (comparing them needs region
       checking), trait constants in patterns, and paths through several
       associated types (`T::A::B`). Methods of traits not in scope on
       primitive types are still reported as not supported yet, since the
       standard library may have them.
  3. *(done)* Operators through `std::ops` and `std::cmp`, with the
     standard library's impls for primitive types, and `Deref` for script
     types.
     - The standard library has `std::ops` (the arithmetic, bitwise,
       shift, compound assignment, `Neg`, `Not`, `Deref`, `DerefMut`,
       `Index` and `IndexMut` traits) and `std::cmp` (`PartialEq`, `Eq`,
       `PartialOrd`, `Ord`, `Ordering`), with impls for every primitive
       type (operators with every combination of references, as core's
       `forward_ref` macros write them), references, tuples of up to twelve
       elements, arrays, `Option` and `Result`.
     - Operators on primitive types use the built-in rules; on any other
       type they call the trait's method (`a + b` is `Add::add(a, b)`,
       `a == b` is `PartialEq::eq(&a, &b)`, `a += b` is
       `AddAssign::add_assign(&mut a, b)`, `*a` and `a[i]` go through
       `Deref` and `Index`), and `DerefMut` and `IndexMut` where the place is
       used mutably. Raw and function pointers compare with the built-in
       operators, as in rustc.
     - Method calls, field access and indexing dereference automatically
       through `Deref` impls as well as references; results record each
       step and each overloaded operator's method.
     - Enum discriminants are checked: `isize` literals, counting up from
       the previous one, never repeated (other written ones are evaluated
       since milestone 4, part 3, step 7.2).
  4. *(done)* The built-in derives `Clone`, `Copy`, `PartialEq`, `Eq`,
     `PartialOrd`, `Ord` and `Default`, and `std::default::Default` with
     impls for primitives, `()`, tuples of up to twelve elements, arrays of
     up to 32 and `Option`.
     - A derive generates the source of its impl as rustc's derive macros
       write it (`bluing-hir/src/lower/derive/`), which is parsed as a file
       of its own and collected into the item's module. The impl bounds
       every type parameter, and every field type that is a path through
       one (`T::Item`), by the trait; `Default` on an enum has no bounds.
       Bodies follow rustc: fields in order, `&&` for `PartialEq`, the first
       unequal field deciding `partial_cmp` and `cmp`, enums ordered by
       their discriminants. `Clone` with `Copy` also derived and no type
       parameters copies `*self` after checking each field is `Clone`;
       `Eq` checks each field through `Eq::assert_receiver_is_total_eq`.
     - `#[default]` marks exactly one unit variant of an enum deriving
       `Default`, and is an error anywhere else.
     - The generated code is hygienic where it matters: it names `std` by
       absolute paths and its identifier patterns are always bindings, so
       the user's constants and unit structs cannot capture them.
     - Problems in generated code are reported at the derive, prefixed
       with the trait, and left out when the item itself has problems
       (which copies of its field types would only repeat).
     - Not supported yet: `derive(Debug)` and `derive(Hash)`, which need
       `std::fmt` and `std::hash` (milestone 6). Constant patterns of
       script types (milestone 4) will need to know which `PartialEq` impls are derived
       (rustc's structural equality): an impl is derived when its file is a
       derive's expansion (`FileData::origin`).
- **3d: coercions, casts and const checking.** *(done)* Reborrowing,
  unsizing, deref and function-pointer coercions, `as` casts, and what
  constant contexts may not do. Constant evaluation, planned here first,
  moved to milestone 4 (see there). In three parts:
  1. *(done)* Coercions, at every coercion site (`let` with a type,
     arguments, returns, struct fields, array elements, assignments, the
     values of blocks, branches and `break`), in rustc's order (in
     `bluing-typeck/src/coerce/`):
     - unsizing behind references and raw pointers: `[T; N]` to `[T]`, and
       a struct to the same struct whose last field unsizes, where only the
       parameters that field alone mentions change (`&S<[u8; 3]>` to
       `&S<[u8]>`); it is not attempted while either pointee is unknown;
     - references to raw pointers and `*mut T` to `*const T`;
     - reborrows (`&mut T` to `&T` or `&mut T`) and deref coercions,
       dereferencing (through references and `Deref`, or `DerefMut` for
       `&mut`) until the pointee is the expected one;
     - function items and constructors to function pointers, and safe
       function pointers to `unsafe` ones.
     - Branches, arms, `break` values and array elements without an
       expected type find a common type as rustc's least upper bound does:
       a later value coerces to the type so far, or else the earlier values
       (adjusted by nothing but reborrows) coerce to the later one's type,
       and two different function items become pointers of their common
       signature, `unsafe` if either function is.
     - Expectations follow rustc: `&expr` whose expected pointee ends in a
       slice or `str` only hints at the type (`&[1, 2]` as `&[u8]`), and
       branches are not guided by an expected type that is still unknown.
     - Method calls try an array receiver last as a slice, borrowed.
     - Results record each coercion's dereferences, borrow (as a reference
       or raw pointer), pointer coercions and the type it produces.
     - Later: unsizing to `dyn Trait` and closures to function pointers
       (milestone 7), and `CoerceUnsized` for the standard library's smart
       pointers (`Box`, `Rc`, milestone 6).
  2. *(done)* `as` casts (`bluing-typeck/src/cast.rs`), checked as rustc
     does once inference is done, after literal fallback (so
     `let x = 66; x as char` casts an `i32`). The target type is a hint
     for literals (`1 as u8`, `65 as char` makes a `u8`). A cast whose
     operand coerces to the type is that coercion; otherwise:
     - numbers to numbers; `bool`, `char` and fieldless enums (no fields,
       and explicit discriminants only on unit variants) to integers; `u8`
       to `char`; nothing to `bool`, enums or function pointers;
     - raw pointers to raw pointers, keeping the pointee's metadata (a
       length, or a parameter's or associated type's unknown metadata) or
       dropping it, never adding it; thin raw pointers and function
       pointers to integers and thin raw pointers; integers to thin raw
       pointers;
     - references only through the coercion to a raw pointer, or, for a
       reference to an array, to a raw pointer to its first element;
       function items are reified first.
     - Results record each cast's kind, and the coercion of its operand.
  3. *(done)* Const checking (`bluing-typeck/src/const_check.rs`), as
     rustc's rejects code in constants, statics and `const fn` bodies
     whether or not it runs: calls to functions that are not `const fn`
     (every trait function, so overloaded operators and `Deref`, by call,
     method, operator or deref coercion), function pointer calls, pointer
     comparisons and pointer-to-integer casts. `const fn` in traits and
     trait impls is rejected where it is written. Whether a value of a type
     that may have a destructor (so far, one holding a type parameter that
     is not `Copy`) is dropped needs move analysis: a constant context
     with such a value is not supported yet until milestone 5.

Macro calls in bodies (`println!`, `vec!`, `assert!`, ...) expand to calls
into `std`, so they arrive with the standard library in milestone 6. Closures,
`dyn Trait` and `impl Trait` values are milestone 7; `async` is milestone 8.

Until milestone 5, programs that rustc rejects only because of moves, borrows
or assignments to immutable variables are accepted: rustc checks those on MIR
too, in its borrow checker. Milestone 5 brings them in parts: moves and
initialization are checked (part 1); borrows and regions are not yet.

Until milestone 4, programs that rustc rejects only because of constant
evaluation are accepted, for the same reason: rustc evaluates constants by
interpreting their MIR, and reports these from MIR passes. Constants and
statics are evaluated now, and the known-panics lints run (steps 3 to 6
of milestone 4, part 3). Constants in types and discriminants are
evaluated when needed (step 7); constants in patterns that are not
literals are evaluated (steps 7.3.2 and 7.3.3). Values too big for wasm32
that code generation would lay out (`let x: [u8; 1 << 31];` in a public
function) are reported as rustc reports them (part 4, step 1.3).

## Milestone 4: MIR, constant evaluation and codegen

MIR is built as rustc builds it, because borrow checking (milestone 5)
must agree with NLL, which works on MIR: the shape of the control-flow
graph, where temporaries live and die, and which reads and borrows the
code makes all decide what NLL accepts. So the pipeline follows rustc's:
typed HIR becomes THIR, a tree in which everything type checking decided
is explicit (each automatic dereference, borrow and coercion, method calls
and overloaded operators as calls of their functions, constants and
statics by reference), and THIR becomes MIR. The new crate `bluing-mir`
holds both.

The runtime model, as rustc's for `wasm32-unknown-unknown`: panics abort
(`-C panic=abort` is the target's default), and integer overflow is
checked (`-C overflow-checks=on`, as a debug build), so that a script
behaves the same however it is built. MIR still has rustc's unwind paths
(cleanup blocks dropping what is live when a call, assertion or drop
panics, ending in `UnwindResume`): rustc builds them whatever the panic
strategy and removes them only after borrow checking, which sees the
values they drop as used. With `struct D<'a>(&'a mut i32)` implementing
`Drop`, `let _d = D(&mut s); s += 1;` before a `panic!()` or an endless
`loop` is E0503 for rustc on `wasm32-unknown-unknown` too, because of the
unwind path alone. Codegen (part 4) leaves them out.

In parts, each complete for what it covers:

1. *(done)* **THIR and region scopes.** The scope tree rustc computes from
   HIR (blocks, statements, the temporaries of each expression and which of
   them live longer: `let x = &temp();`), and THIR built from typed bodies.
   - Region scopes (`bluing-mir/src/scope/`) follow rustc 1.98's region
     resolution for edition 2024: destruction scopes for statements, block
     tails, branches, arms and conditions (a condition or guard that is
     not a `let`, `&&` or `||` is a terminating scope; a guard and the
     arm's body after it share a `MatchGuard` scope for the guard's
     bindings; a constant's body is a destruction scope), `if let`
     scrutinees living
     through the `then` branch, and extended temporaries (`&temp` and
     `ref` bindings in `let` initializers, through struct, tuple, array and
     tuple constructor fields, casts, block tails, `if` and `match`
     branches; to the end of the program in constants). Borrow checking
     will verify them against rustc's fixtures in milestone 5.
   - THIR (`bluing-mir/src/thir/`) mirrors rustc's: adjustments as
     expressions (overloaded dereferences as calls of `Deref::deref` and
     `deref_mut`), method calls and overloaded operators, indexing and
     dereferences as calls, constructor calls and unit structs as
     aggregates, statics as dereferences of references to them, scope
     wrappers, and patterns with the dereferences of default binding modes.
     User type annotations (rustc's `AscribeUserType`), which only borrow
     checking needs, come with it in milestone 5.
   - Type checking now does what rustc's does where THIR shows it: a
     block's tail is the coercion site of its value; a reference taken by
     value as a method receiver is reborrowed (`&*r`); branches without an
     expected type coerce to a fresh type variable, which falls back to `!`
     when only values of type `!` flowed into it (edition 2024); `while` is
     desugared as rustc does; each automatic dereference records its type,
     automatic `&mut` borrows whether they are two-phase, and struct
     updates their field types.
2. *(done)* **MIR building** for everything type checking supports
   (`bluing-mir/src/build/`, MIR itself in `bluing-mir/src/mir/`), ported
   from rustc 1.98's `rustc_mir_build` function by function, so that each
   body's MIR is rustc's (`-Zdump-mir=built`) up to printing: locals,
   places and temporaries with their `StorageLive`/`StorageDead`, overflow,
   division, shift, negation and bounds checks as `Assert` terminators,
   `FalseEdge`/`FalseUnwind`, `PlaceMention`, two-phase borrows, calls
   whose return type is uninhabited having no return edge, `match` lowered
   to rustc's decision tree (candidates, buckets, or-patterns expanded into
   subcandidates, guards with by-reference bindings and the fake borrows
   that keep guards from changing what was tested), `let ... else`, the
   drop trees of `break`, `continue`, `return` and conditions, and drops
   of values whose type may need them. The driver builds MIR when
   checking reported nothing, and validates it: the validator
   (`mir/validate/`) checks every block, place projection, assignment,
   call, switch and assertion; a problem is a compiler bug.
   - Region identity in type checking. Which reborrows, coercions and
     least upper bounds MIR has depends on whether two lifetimes are the
     same region variable in rustc's type checking: a `&mut` coerced to
     itself is reborrowed (`&*x`) only when the target type differs from
     the source's, which with region variables it usually does. So type
     checking now makes lifetimes as rustc makes region variables
     (`Region::Infer`: fresh ones for elided lifetimes in the body, each
     use of a signature's late-bound or elided lifetimes, each autoref and
     reborrow) and relates them as rustc does without solving anything:
     subtyping generalizes a type variable's value with fresh lifetimes
     but in invariant positions (variances, `bluing-ty/src/variance.rs`,
     are computed as rustc's), least upper and greatest lower bounds make
     one new lifetime per pair. Regions are erased only in final types.
     One approximation: generalizing leaves a nested unresolved type
     variable shared, where rustc makes a new one related by a subtype
     obligation; no difference in MIR has come from it.
   - Coercion sites as rustc's: a `let` initializer coerces to a fresh
     type variable (an explicit `ref` binding makes it equal instead),
     return expressions and the body's tail share one `CoerceMany` with
     the return type, `if` and `match` branches coerce to the expected
     type adjusted for branches (a `match` does not coerce to `()`), and
     the `break` of a desugared `while` is a statement without semicolon,
     so its `!` is coerced to `()`. A reified function pointer records
     whether it is `unsafe`, and an unsizing autoref its pointer coercion.
     A call's arguments (of functions, constructors and methods) are
     checked as rustc's `check_argument_types` (`bluing-typeck/src/
     args.rs`): the callee's result made a subtype of the expected type,
     speculatively (rolled back, the variables it made fresh, as rustc's
     `fudge_inference_if_ok`, if the parameter types are well-formed),
     gives each argument's expected type; the argument is coerced to it,
     and the parameter's type must equal it. So `Some(f)` where
     `Option<fn()>` is expected reifies `f` (fixed on 2026-10-28; before,
     a false mismatch).
   - Still to come: user type annotations (milestone 5); source scopes and lint levels, which
     part 3's MIR lints need. String patterns call `<str as
     PartialEq>::eq`, which `std` implements since part 3's step 7.3.3.
3. **Constant evaluation**, interpreting MIR: constants, statics, the
   constants types and patterns need (array lengths, const arguments,
   discriminants), the final value checks, and the lints rustc reports from
   MIR passes (`arithmetic_overflow`, `unconditional_panic`,
   `long_running_const_eval`). What rustc evaluates when it compiles a
   library to an object file, which the oracle does: every free constant
   item and static (even unused ones, and those inside generic functions),
   and every constant a body uses that does not depend on the body's
   generic parameters (`S::C` in a generic or unused function too). An
   associated constant is evaluated only where it is used, so with
   concrete types for a generic impl's. In steps, each a commit:
   1. *(done)* **Lint levels and source scopes.** See "Lints and
      attributes": lint levels, warnings, attribute positions, targets
      and input, and the deny-by-default lints the subset can trigger.
      MIR has rustc's source scopes: one where an expression, statement,
      arm, parameter or binding has lint levels different from around
      it, and one where each `let`, `if let`, arm and the parameters'
      patterns make their variables visible. THIR records each node's
      lint root (the innermost node with lint level attributes around
      it), which source scopes keep for the MIR lints of later steps.
   2. *(done)* **Layout** of every type as rustc computes it for
      `wasm32-unknown-unknown` (`rustc_abi`): sizes, alignments, field
      order and offsets (fields reordered by alignment with the largest
      niche at an end, unless `repr(C)`), enum tags (the smallest integer,
      widened to the first fields' alignment) and niches (the other
      variants in invalid values of the largest's fields, when that is
      smaller), scalar and scalar pair passing. `bluing-ty/src/layout/`
      describes and computes layouts from fields, `bluing-typeck`'s
      `layout_of` each type's, as rustc's `layout_of`.
      `crates/bluing-typeck/tests/layout` compares them with rustc's
      `#[rustc_dump_layout(debug)]`. With layouts come the checks that
      need them: `repr(transparent)` (at most one field that is not
      trivial, E0690, where stable rustc 1.98 counts zero-sized fields
      holding a `repr(C)` type, or a type of another crate with private
      fields, as not trivial; one variant, E0731), `repr` on an enum
      without variants (E0084), and the `deref_nullptr`,
      `invalid_reference_casting` and `uninhabited_static` lints. Types
      too big for wasm32 are reported where code generation lays out what
      it compiles (part 4, step 1.3).
   3. *(done)* **The interpreter**, as rustc's
      (`rustc_const_eval::interpret`, in `bluing-mir/src/interpret/`),
      run by the driver after MIR is built and valid, when checking
      reported nothing:
      - Memory: allocations of bytes, each initialized or not, with the
        provenance of the pointers in them (a pointer read or written in
        part is an error, as at compile time in rustc). Each local is an
        allocation from `StorageLive` to `StorageDead`; a frame's return
        place is its own `_0`, copied to the caller's place once the frame
        is popped (so a static's frame cannot reach the static, but its
        result goes there), and the root frame's locals stay for interning
        (temporaries extended to the end of the program). Every access
        checks provenance, liveness, bounds and alignment; writes check
        the memory may be written (global memory may not: "writing to
        allocN which is read-only", or for a mutable static "modifying a
        static's initial value from another static's initializer") and
        the pointer may (a shared reference's may not). A constant may not
        read mutable global memory, a static may; a static reading itself
        is an error. Pointers keep rustc's immutability: from shared
        references and string constants.
      - Operators, casts (float to integer saturating, NaN results the
        preferred NaN), discriminants with direct and niche tags,
        constructors and calls of `const fn`s (with their generic
        arguments), and the assertions MIR has, whose failures are E0080
        with rustc's messages. Fake reads, fake borrows and place mentions
        do nothing and drops are of values that need none, as in rustc's
        MIR after borrow checking.
      - What is evaluated: every free constant and static, and the
        constants any body requires (step 4) that do not depend on generic
        parameters, also generic and unused functions'; a trait's associated
        constant is the impl's that proves the trait for the types, or
        the trait's default (rustc's `Instance::resolve`, in
        `bluing-typeck/src/traits/instance.rs`). E0080 is reported at the
        root frame's statement, cycles as E0391.
      - Interning and validity: the final value's memory, and all it
        points to, moves to global memory, immutable but for a mutable
        static's; then it is checked valid for its type (scalars
        initialized and in range, enum tags, references aligned, not null
        and to live memory, recursively but for other statics), with
        rustc's paths (`at .b.<enum-tag>`). A pointer to memory no longer
        live is reported after validity, as rustc does.
      - E0764 (a mutable borrow of a temporary extended to the end of the
        program in a constant's or immutable static's value) is rustc's
        MIR const checking (`bluing-mir/src/check_consts.rs`, with
        `MaybeStorageLive`), not interning; a body with such an error is
        not evaluated, as rustc's tainted bodies.
      - `long_running_const_eval`: steps are counted where rustc's
        `CtfeLimit` pass puts counters (blocks ending in a call, or with a
        back edge, on the graph without false edges); the lint fires at
        2,000,000 steps, where the innermost frame is but at the level
        where the root frame is (rustc's lint node, a diagnostic's
        `lint_node`), and denied (its default) stops the evaluation; past
        4,000,000, a warning at each power of two.
      - `bluing-mir/tests/statics` compares evaluated statics with rustc's
        byte for byte (`rustc-statics.py`, from `-Zdump-mir`).
   4. *(done)* **Promotion** of constant expressions behind references
      (`&3` lives as long as the program), as rustc's `mir_promoted` does
      before borrow checking (`bluing-mir/src/transform/`), and evaluation
      of the promoted constants:
      - The passes rustc runs on MIR up to borrow checking: the
        control-flow graph simplified once built (`SimplifyCfg`: goto
        chains collapsed, a block merged into its only predecessor, blocks
        nothing reaches removed; switches whose targets are all the same
        stay before borrow checking), then the body's required constants
        found (those in blocks it reaches whose evaluation may fail, as
        `RequiredConstsVisitor`), promotion, and the graph simplified
        again. `bluing-mir/tests/promoted` compares the result and the
        promoted bodies with rustc's (`rustc-mir.py --promoted`).
      - Promotion is `promote_consts.rs` ported: a borrow is promoted when
        the borrowed temporary is assigned once from operands that are
        constants or promotable temporaries, by an operation that cannot
        fail (a division only by a known divisor that is not zero, or
        not -1 with a known minimum dividend; an index only known to be in
        bounds of an array; no pointer comparisons or pointer-to-integer
        casts), and has neither interior mutability nor anything to drop;
        a mutable borrow only of `[]`. In constants and statics a
        `const fn` call is promoted too, in a block every evaluation that
        finishes goes through, and in a static a static read by value.
        A temporary used again is copied rather than moved out.
      - Qualifs (`bluing-mir/src/check_consts/`, rustc's `qualifs.rs` and
        `resolver.rs`): whether a value may have interior mutability
        (`HasMutInterior`) or need dropping (`NeedsDrop`), by how it is
        computed, and for a constant item's value by a dataflow analysis
        of its body (rustc's `mir_const_qualif`, with its join that only
        joins borrowed locals when the qualified ones did not change).
        Every constant context's body is const checked before it is
        promoted, also for E0764; a cycle there is E0391 ("when const
        checking"). No type has interior mutability yet (no `UnsafeCell`)
        and none has a destructor (no `Drop`): only type parameters and
        associated types may have either, and structs and enums have them
        only through their fields. When `std` gains them (milestone 6),
        `HasMutInterior` and `NeedsDrop` must learn them, and the
        functions rustc marks `#[rustc_promotable]` (promoted in any body:
        `mem::size_of`, `ptr::null`, the integers' `max_value`) must be.
      - Promotion may evaluate constants (an index or divisor), so the
        evaluator owns every body's MIR and promotes each when it is first
        needed (`interpret/bodies.rs`), as rustc's queries do; promoting a
        body that a constant it evaluates calls is E0391 ("when promoting
        constants in MIR").
      - A promoted constant is evaluated once for its owner's generic
        arguments, interned as an immutable constant (`&mut []` allowed,
        with no bytes), validated as rustc validates promoted values (not
        looking into statics), and may read mutable statics if promoted
        out of a static. Every frame pushed evaluates its body's required
        constants first, as rustc's interpreter does, so one that fails
        fails the evaluation even where it is not reached. With promotion,
        using memory no longer live (a dangling pointer in a final value,
        a read after a local's `StorageDead`) is the error rustc reports.
   5. *(done)* **Runtime MIR**: the passes rustc runs on MIR after
      borrow checking, up to its known-panics lint
      (`run_analysis_cleanup_passes` and `run_runtime_lowering_passes`;
      `bluing-mir/src/transform/runtime/`), which the lint (whose results
      depend on blocks and the order it visits them in) and code
      generation see. Moved here from milestone 5 on 2026-10-27: the lint
      cannot be faithful without it. The driver lowers every body and
      promoted constant and validates the result;
      `bluing-mir/tests/runtime` compares it with rustc's
      (`rustc-mir.py --runtime`, its `runtime` dump).
      - `CleanupPostBorrowck` (fake reads and borrows become `nop`s,
        false edges gotos, array-to-pointer and mut-to-const coercions
        `PtrToPtr` casts), `SimplifyCfg` (now stripping `nop`s),
        `Derefer` (a place dereferencing a pointer it reaches through a
        projection reads it into a deref temporary first) and
        `EraseDerefTemps` (those reads become `no_retag` copies: `Use`
        records rustc's `WithRetag`), critical call edges split, and
        `AbortUnwindingCalls`: on wasm32 under `panic=abort` nothing
        unwinds, so in functions every unwind edge becomes `unreachable`
        and the cleanup blocks go (constants and statics keep theirs).
      - Drop elaboration (`transform/elaborate/`): move paths (the places
        moved out of or initialized whose type needs dropping, as
        `rustc_mir_dataflow::move_paths`, seeing through deref
        temporaries), the maybe-initialized and maybe-uninitialized
        dataflow (with rustc's precise enum drop elaboration: a match on a
        discriminant tells which variant's fields are there), and
        `ElaborateDrops`: drops of what is surely gone go, of what may be
        test a drop flag set and cleared where the value is initialized
        and moved out of, and of what is partly moved out of drop what is
        left (ladders over fields, a switch on an enum's variant, array
        elements by constant index and ranges). Milestone 5 builds moves
        and initialization on this.
      - rustc's passes here that cannot change Bluing's MIR do not run:
        `ImpossiblePredicates` (stable Rust rejects where clauses that
        cannot hold), `RemoveNoopLandingPads` (only when panics unwind),
        `PostAnalysisNormalize` (no opaque types), `AddMovesForPackedDrops`
        (no `repr(packed)`), `ElaborateBoxDerefs` and `StateTransform` (no
        `Box`, no coroutines). The drop of an array's elements through a
        loop over it as a slice is ported but cannot be reached yet: only
        an array of unknown length takes it, which no pattern can move out
        of (E0730); drop glue in code generation will.
      - `Subtyper` inserts a `Subtype` cast where a value's type is a
        subtype of its place's by a higher-ranked function pointer
        (`for<'a> fn(&'a u8)` stored as `fn(&'static u8)`); it came
        with function pointer binders in milestone 5, part 2.2.
   6. *(done)* **The known-panics lint** (`arithmetic_overflow`,
      `unconditional_panic`), rustc's `KnownPanicsLint`
      (`bluing-mir/src/known_panics/`), run by the driver on each body's
      runtime MIR once constants are evaluated:
      - Constant propagation as rustc's: each block visited once, depth
        first from the start, what is known carried from block to block
        (a `switchInt` on a known value goes only to its target); locals
        borrowed, dropped or too big (1024 bytes) are not propagated, and
        those assigned more than once only within their block
        (`CanConstProp`). Values are immediates, aggregates by field, or
        unknown; operators, numeric casts and discriminants are the
        interpreter's, and constants are evaluated (those of a scalar
        layout give immediates, as rustc's), unless they or the rvalue
        mention generic parameters. It reports shifts by at least the
        width, overflowing additions, subtractions, multiplications and
        negations, and assertions known to fail (indexes, divisions and
        remainders by zero, `MIN / -1`), with rustc's messages, where
        rustc reports them (`tests/oracle.rs` compares positions).
      - Which bodies: functions and associated constants (rustc evaluates
        free constants and statics instead), and their promoted constants
        where rustc makes the promoted constants' runtime MIR: when one of
        them was evaluated (by constant evaluation, or by the lint on the
        owner's body), or the owner is a `const fn` or constant, whose MIR
        rustc encodes for other crates. rustc also encodes (and so lints
        the promoted constants of) reachable generic and `#[inline]`
        functions, and lints those code generation evaluates; until Bluing
        knows what is reachable and what code generation compiles (part
        4), a lint that only such a promoted constant would get (negating
        a minimum or an overlong shift behind `&` in a generic function)
        is reported as not supported yet.
      - With it, `overflowing_literals` counts negations as rustc's lint
        does: a literal under an even chain of negations is not negated
        (`-(-128i8)` is out of range).
   7. **Constants in types and patterns**: array lengths, const arguments
      and discriminants that are not literals, discriminant casts, and
      constants in patterns (which need rustc's structural equality),
      evaluated when type checking needs them. Decided on 2026-10-27:
      constants are evaluated on demand, as rustc's queries evaluate them,
      which reorders the pipeline (type checking may build and run MIR).
      In three steps, each a commit:
      1. *(done)* **On-demand evaluation**, with array lengths, const
         arguments and defaults (expressions, and lone names of constants
         and other values) and repeat counts:
         - Anonymous constants are bodies of their own
           (`BodyOwner::AnonConst`, `bluing-hir/src/body/anon.rs`), found
           while resolving signatures and bodies, lowered and resolved in
           the scope around them, and named as rustc names them
           (`f::{constant#0}`, `S::a::{constant#0}` in a field's type).
           One that is only a const parameter's name (maybe in braces) has
           no body and is the parameter, as rustc's AST lowering decides.
           Resolution follows rustc's constant ribs: a constant that is not
           a lone name may not use generic parameters ("generic parameters
           may not be used in const operations"), lifetimes or a trait's
           `Self`, but a repeat count may use type parameters; none may use
           the local variables around it (E0435), also as a lone-name
           const argument (`f::<n>()`). A lone name that is a value
           (constant, function, static) is a const argument, as rustc's
           `!res.matches_ns(TypeNS)`.
         - Types hold them unevaluated (`Const::Unevaluated`); collecting
           signatures evaluates nothing. Lowering one gives it its type
           (rustc's `feed_anon_const_type`), and one whose body is a
           literal of that type (maybe negated or in braces) is its value,
           truncated to the type (`try_lower_anon_const_lit`): type
           checking its body reports a literal out of range. Normalizing a
           type evaluates the unevaluated constants in it, as rustc's
           normalizer does: in bodies, item checks and layouts. `S: Sized`
           does not normalize the last field (rustc's
           `adt_sized_constraint`), so a `const fn` giving an array length
           of `S` may use `&S`.
         - `bluing-ty` defines `ConstEval`, which normalization calls;
           `bluing-mir`'s `Queries` implements it and owns what is computed
           per body: type checking results, built MIR, qualifs, promotion
           and the evaluator's state (`EvalState`; an `Evaluator` is a view
           of the type context, the queries and an environment). It is
           passed alongside `TyCx` to the solver, `FnCtxt`, item checks,
           `BodyEnv`'s methods and the MIR passes. Evaluating a constant
           type checks and builds the bodies it runs when first needed; the
           driver's loop over every body then finds them done. Cycles are
           E0391 ("evaluating type-level constant", "type-checking",
           "building MIR for").
         - A body is built only if its own type checking found no errors
           and left no error types (`TypeckResults::tainted_by_errors`);
           what runs after promotion still waits for a crate without
           errors. Other crates' bodies (`std`'s) stay not supported yet
           when evaluation needs them.
         - A repeat count is evaluated with its function's parameters as
           they are, in its own environment (rustc's
           `RepeatExprCount` anon consts): if its value depends on them
           (the interpreter's `TooGeneric`) it is "constant expression
           depends on a generic parameter"; if not, but its MIR mentions
           them, the `const_evaluatable_unchecked` warning. A `Self` whose
           type has parameters in an anonymous constant that may not use
           them is "generic `Self` types are currently not permitted in
           anonymous constants".
         - rustc builds no MIR for trivial constants (`_0 = const value`,
           `trivial_const`); Bluing builds, promotes and lowers theirs too,
           which changes nothing it reports.
      2. *(done)* **Discriminants**, evaluated when needed, as rustc's
         `AdtDef` computes them, and discriminant casts:
         - A written discriminant is an anonymous constant
           (`AnonConstKind::Discriminant`, named `E::A::{constant#0}`) of
           the enum's discriminant type, `isize` (Bluing supports no
           `repr(inttype)`), fed when collecting; a literal of that type is
           its value without evaluation, as for constants in types.
           Resolution follows rustc's rib for them: no generic parameter,
           even as a lone name ("generic parameters may not be used in enum
           discriminant values"), and no `Self` that has them. In a struct's
           or enum's definition `Self` is a type only (rustc's
           `SelfTyAlias`): `Self::A` names a variant, but `Self` as a value
           (E0423), struct literal of an enum (E0071) or pattern (E0532) is
           an error.
         - Values are computed when asked (`TyCx::discriminants`,
           `discriminant_for_variant`, `discriminant_def_for_variant`,
           rustc's), through the evaluation provider: by layouts (only of
           an enum with several variants, as rustc's lazy iterator, so a
           single variant's discriminant may mention its enum), MIR
           building (`switchInt` values), the interpreter, drop
           elaboration and the known-panics lint. A discriminant whose
           evaluation fails (E0080, reported once) counts as the previous
           one plus one, as in rustc.
         - Item checks (`bluing-typeck/src/enums.rs`) follow rustc's
           `lower_enum_variant_types` and `check_enum`: an implicit
           discriminant after `isize::MAX` overflows (E0370), explicit
           discriminants with a variant that has fields need
           `repr(inttype)` (E0732, reported as unsupported), and
           duplicates are E0081, once per value, at the enum.
         - A cast of a unit variant (`E::C as isize`) is, in THIR, the
           written discriminant it counts from as a constant
           (`ConstantValue::Unevaluated` of `ConstDef::Anon`, with the
           enum's arguments) plus its offset, or the offset alone, as
           rustc's `mirror_expr_cast`; so a discriminant naming another
           variant's needs no layout. Cycles are E0391 ("simplifying
           constant for the type system").
      3. **Constants in patterns**, in three parts, so that patterns are
         taken apart once, in THIR, and constants in them are evaluated
         where rustc evaluates them (with its cycles):
         1. *(done)* **Exhaustiveness on THIR.** rustc builds THIR only for a body
            whose type checking found no errors (`thir_body`) and checks
            exhaustiveness, refutability, range patterns and the lints of
            patterns (`bindings_with_variant_name`) on THIR patterns
            (`check_match`), which `mir_built` runs first. Bluing did
            this in type checking, on HIR patterns, so it also reported
            non-exhaustive matches in bodies with type errors, which rustc
            does not. The check moves to `bluing-mir` as rustc's: a THIR
            query and a `check_match` query in `Queries`, run by the
            driver on every body after type checking it, with the
            usefulness algorithm reading THIR patterns and places. No new
            language features. Pattern lowering follows rustc's where
            THIR now reports: a pattern the parser could not read has the
            error type (rustc's `PatKind::Err`), so its body gets no THIR;
            ranges are rustc's `lower_pattern_range` (missing bounds are
            the type's extremes, `x..` includes the maximum, `x..=x` is the
            constant `x`, `..MIN` is E0579, and an overflowing literal
            bound is reported instead of an empty range); a pattern whose
            lowering failed is `PatKind::Error`, and its body's matches
            are not checked further. E0029 stays in type checking, as
            rustc's `check_pat_range`.
         2. *(done)* **Constants as valtrees.** A literal or constant in a
            pattern is a valtree (`interpret/valtrees.rs`, rustc's
            `const_to_valtree`: a leaf per scalar, a branch per string,
            slice, array, tuple or struct, an enum's starting with its
            variant's index; a reference is its pointee's), which
            `thir/build/const_to_pat.rs` turns into the pattern, as
            rustc's `lit_to_const`, `unevaluated_to_pat` and
            `valtree_to_pat`. THIR building evaluates the constant
            (`Evaluator::eval_const_valtree`, in the body's environment),
            so a constant whose pattern needs itself is a cycle through
            `thir_body` (E0391, "building THIR for" where rustc says
            "checking if `A` is a trivial const", at the initializer
            where rustc points at the item). Supported: integers, `bool`,
            `char`, floats (NaN is an error), `&str`, arrays, slices and
            references to them; a constant of a trait for a known type; a
            constant of a generic impl whose value does not depend on the
            parameters. One that does is E0158 (`EvalError::TooGeneric`,
            which `eval_const` passes on unreported, as rustc's); one
            that fails to evaluate is reported once, at the constant.
            THIR's `ConstValue::Float` holds the type's bits. `i8::MIN`
            waits for the standard library (milestone 6).
         3. *(done)* **Structured constants.** Structs, enums and tuples
            match field by field (an enum's valtree starts with its
            variant's index), with rustc's checks: a struct or enum must
            implement `StructuralPartialEq` (`type_marked_structural`,
            with no where clauses), which `#[derive(PartialEq)]` writes
            before `PartialEq` (and `std` for `Option`, `Result` and
            `Ordering`, which Rust derives); and the constant's type must
            implement `PartialEq` (`type_has_partial_eq_impl`), both
            "constant of non-structural type" errors. For that bound,
            `std` now implements `PartialEq` and `Eq` for `str` and
            slices (see "Files, crates and the standard library"); the
            solver's `holds_unless_std_pending` tells when it waits for
            impls `std` still lacks (function pointers), reported as not
            supported yet.
            `StructuralPartialEq` is unstable, rustc's stability check
            ported for it: `std` marks items `#[unstable(feature =
            "...")]` (`Hir::unstable`), and name resolution reports a
            script's path or import naming one (E0658, `unsupported`),
            except in a derive's expansion whose macro allows the feature
            (`Hir::internal_unstable`, rustc's `allow_internal_unstable`).
4. *(done)* **Wasm codegen** for integer and struct code: layout, a stackifier for
   the control-flow graph, and the module writer. Decided on 2026-10-27:
   in five steps, each a commit. Steps 1 and 2
   are ports of rustc, checked against rustc's output; steps 3 to 5 are
   Bluing's own (rustc lowers through LLVM) and are checked by running.
   1. **Reachability and the collector**, rustc's analyses before code
      generation, in three parts, each a commit (decided on 2026-10-27):
      1. *(done)* **Effective visibilities and the reachable set.**
         Which items other crates can name or reach, and from them the
         items a library exports, as rustc computes them when it compiles
         a library (Bluing compiles a script as one, as the oracle does):
         - Effective visibilities (`bluing_hir::effective_vis`, rustc's
           `middle::privacy` table): each definition's visibility at the
           `Direct`, `Reexported`, `Reachable` and
           `ReachableThroughImplTrait` levels, for definitions, fields,
           constructors, impls and imports (`VisDef`). Name resolution's
           part (`effective_vis/resolve.rs`, rustc_resolve's
           `effective_visibilities.rs`) walks the module tree, enums and
           traits to a fixed point, following each binding's re-export
           chain, for which the resolver now records what each single
           import resolved to and what each glob imports from. The type
           level (`bluing_ty::privacy`, rustc_privacy's `EmbargoVisitor`)
           raises what reachable items' interfaces name (generics,
           bounds, types, an impl's trait, signatures of function item
           types, the traits of projections) to `Reachable`, as far as
           its own visibility allows, makes an impl as visible as the
           outermost definitions of its type and trait, and checks
           again, through a queue, what a change affects. Two
           differences, which only change the effective visibilities of
           imports themselves (no exported item): a re-export chain
           through a single-segment `use name;` found lexically ends
           there, and of ambiguous glob imports of a name only the first
           is followed (rustc also raises the most visible one).
           `crates/bluing-typeck/tests/effective_vis` compares them with
           rustc's `#[rustc_effective_visibility]`
           (`rustc-effective-vis.py`).
         - The reachable set (`bluing-mir/src/mono/reachable.rs`, rustc's
           `reachable.rs`): what is public at
           `ReachableThroughImplTrait`, the items of trait impls other
           crates cannot see and a local trait's provided methods, then
           what the bodies of generic, `#[inline]` and `const` functions,
           provided methods and associated constants name (paths, method
           calls, the anonymous constants in them), and what constants'
           and statics' values point to. `cross_crate_inlinable` is
           rustc's without optimizations: constructors and functions
           marked `#[inline]` or `#[inline(always)]` (the HIR records the
           first well-formed `#[inline]`, which rustc keeps).
           `Reachability` answers `is_reachable_non_generic` (the
           collector's roots) and `should_encode_mir`.
         - The known-panics lint on the constants promoted out of a
           function whose MIR rustc encodes (reachable and generic or
           `#[inline]`) is reported as rustc reports it
           (`reject_known_panics_promoted_reachable`); where only code
           generation's evaluation decides, it stays not supported yet
           until the collector (`subset_known_panics_promoted`).
      2. *(done)* **Instances and the collector**
         (`bluing-mir/src/mono/`, rustc's `rustc_monomorphize/src/
         collector.rs` with the lazy strategy, as for a library):
         - Roots: every static, and each function and impl method that
           is not generic and is exported compiled
           (`is_reachable_non_generic`). From each item, what its runtime
           MIR uses in the blocks that run once monomorphized
           (`mono_reachable`: a `switchInt` on a constant, or on a local
           just assigned one, goes only to its target): calls and
           functions made pointers, resolved at the concrete types
           (`Instance::resolve`, `Solver::resolve_fn`: an impl's method or
           the trait's default), statics and functions the values of its
           constants point to, and what statics' values point to. What a
           body only mentions (rustc's `MentionedItems` pass: calls,
           reified functions and drops, also in blocks that do not run)
           is visited for its constants without being collected, so a
           failing constant fails whether or not code is removed. Each
           instance's required constants are evaluated with its arguments
           (an E0080 reported once at the constant, without rustc's notes
           on where it was used); past rustc's recursion limit (128
           instantiations of a function within itself) collection stops
           with `recursion-limit`.
         - Instances (`InstanceDef`): a function's or constructor's own
           body, an intrinsic (no body, never collected), and the clone
           shim (`shim.rs`, rustc's `build_clone_shim`, with rustc's shim
           passes) of a type whose `Clone` is built in: a tuple's clones
           each field, a `Copy` type's copies. Bluing's `std` gives arrays
           and `!` a built-in `Clone` where Rust's core has impls; a `Copy`
           array's clone copies as that impl does, and one of a type that
           is not `Copy` is not supported yet (`subset_clone_array`).
         - `std` is compiled with the script: once checking found no
           errors, `Queries` builds other crates' bodies when the
           collector needs them, trusted (the interpreter still refuses
           them in constants). Each body's runtime MIR is a query
           (`Evaluator::runtime_mir`), lowered once.
         - Not collected yet, as nothing in the subset needs them: rustc's
           panic functions for assertions (a panic aborts, `unreachable`),
           drop glue (no type needs dropping before `Drop`), vtables (no
           trait objects before milestone 7).
         - Types carry rustc's `TypeFlags` (parameters, aliases, regions,
           inference variables, unevaluated constants), computed when
           interned, so folders skip what they would not change: without
           them a type doubling at each instantiation made folding
           exponential.
         - With the collector, the known-panics lint on promoted
           constants runs exactly where rustc makes their runtime MIR,
           also for those code generation evaluates (`subset_known_panics_
           promoted` became `accept_known_panics_promoted_unused` and part
           of `reject_known_panics_promoted`).
         - `crates/bluing-mir/tests/mono` compares the script's collected
           items with rustc's `-Zprint-mono-items=yes`
           (`rustc-mono.py`; `std`'s are rustc's upstream crate's, which
           it links), printed as rustc prints them (`mono/print.rs`).
      3. *(done)* **Types too big for wasm32** (`mono/layouts.rs`),
         reported (`too-big`) where rustc's code generation lays out what
         it compiles, once collection found no errors: for each collected
         function instance, its ABI's return and argument types (at the
         function: its name, where rustc points at the item's start), each
         local (at its declaration), and each place its blocks that run
         project through (rustc gives those no place; Bluing gives the
         statement's). The error is fatal in rustc, so only the first is
         reported; which instance comes first follows the collected items'
         order, where rustc's follows its codegen units, so with several
         the one reported may differ. Code that is not compiled (an unused
         private function, a generic one never instantiated) may have such
         types, as in rustc (`accept_too_big_unused`).
   2. *(done)* **Function ABI and the module writer**, in the new crate
      `bluing-codegen`:
      - `abi.rs`: rustc's `fn_abi_of_instance` for the Rust ABI on wasm32
        (`rustc_ty_utils/src/abi.rs`, `adjust_for_rust_abi`): a value
        without data is ignored, a scalar passed directly (a `bool`
        extended with zeros), a scalar pair as its two scalars, an
        aggregate of at most 4 bytes as an integer of its size, anything
        else by pointer, and a result bigger than 8 bytes through a
        return pointer (a `u128` too). `crates/bluing-codegen/tests/abi`
        compares the pass modes with rustc's `#[rustc_abi(debug)]`
        (`rustc-abi.py`). The wasm signature is Bluing's own (rustc
        leaves it to LLVM): integers up to 32 bits and pointers as `i32`,
        a 128-bit integer as two `i64`s (low half first), a return
        pointer as the first parameter, a pair result as two results
        (multi-value, which rustc's wasm32 target enables, as it does
        bulk memory, sign extension and saturating float-to-integer
        conversions).
      - `wasm/`: the binary encoder (types made unique, imports,
        functions, one table, one memory, globals, exports, active
        element and data segments, the `name` section's function names),
        with every MVP instruction and those features'.
      - `memory.rs`: linear memory as rustc links wasm32: a 1 MiB shadow
        stack first, growing down from its top (the `__stack_pointer`
        global's initial value), then each global allocation code uses
        (a static's memory, a constant's value, a string literal), placed
        when first asked for, aligned, with what it points to; bytes not
        initialized are zeros, and each pointer in them is relocated to
        its target's address plus its offset, or, for a function, to its
        table index. The table's slot 0 stays empty, so a function
        pointer is never null (`Option<fn()>` has its niche).
      - Tests: modules written from programs' collected items and statics
        validate with `wasmparser` (a dev-dependency), with signatures as
        the ABI says and statics relocated (`tests/module.rs`); every
        instruction form reads back (`tests/encode.rs`). Assembling a
        script's module (function indices, the table, exports) comes with
        lowering bodies (step 4): until then the tests' functions are
        `unreachable`.
   3. *(done)* **The stackifier**: wasm's structured `block`/`loop`/`if`
      from MIR's control-flow graph, by Ramsey's "Beyond Relooper"
      (ICFP 2022), in `bluing-codegen/src/stackify/`:
      - The graph (`Cfg`) is a function's runtime MIR once
        monomorphized: only the blocks `mono_reachable` keeps, a
        `switchInt` on what is then a constant as a jump to its target
        (as rustc's code generation branches), and no unwinding edges (a
        panic aborts). Its dominators are rustc's Lengauer-Tarjan
        (`bluing-mir/src/graph/dominators.rs`, a port, over a
        `ControlFlowGraph` trait as rustc's, for borrow checking too).
      - The translation follows the paper: the dominator tree from the
        start, a back edge's target in a `loop`, a block with two or more
        forward predecessors after a `block` in its immediate
        dominator's code (the latest in reverse postorder outermost), any
        other block placed where its one forward edge is taken. A
        `switchInt` with one value is an `if`; with more it is a table
        whose every target is a label (a `block` around the switch for
        each target placed after it), so lowering may use `br_table` or a
        chain of `br_if`. It works on a stack of its own, not by
        recursion, since the dominator tree is as deep as the longest
        chain of blocks. MIR built from Rust is reducible, so an
        irreducible graph is a compiler bug (a panic).
      - The result is a sequence of items as wasm writes them (`block`,
        `loop`, `if`, `else`, `end`, each block's code, `br` with its
        depth, and tables), which lowering (step 4) fills with
        instructions.
      - Tests (`bluing-codegen/tests/stackify.rs`): hand-built graphs
        (branches, early return, loops, breaks out of nested loops,
        tables, a chain of 100,000 blocks), and every function of `std`
        and of `bluing-mir`'s test programs, generic and as collected;
        each result is checked to run as its graph does (every block's
        code once, every edge a branch out of an enclosing `block` or
        back to an enclosing `loop` landing on its target, or straight
        into it) and to validate with `wasmparser`.
   4. *(done)* **Lowering bodies: scalars, calls and control flow**, in five
      commits (agreed 2026-10-28), in `bluing-codegen/src/lower/`:
      1. *(done)* **Module assembly, locals and the run harness.**
         - The module: each collected function instance a wasm function,
           in collection order (intrinsics are lowered where they are
           called); the script's functions that other crates could call
           and that are not generic exported by their paths; the memory
           (the shadow stack, so far) and `__stack_pointer`.
         - Which locals are wasm locals (`analyze.rs`): rustc's
           `analyze.rs` (`non_ssa_locals`) for wasm. A local of a scalar
           or scalar pair layout is an operand, one or two values in wasm
           locals, unless it needs a place: borrowed, written through a
           projection, read through a projection an operand cannot take
           (only fields, and the one variant of a layout with one), or
           dropped with a destructor. Unlike rustc, a local assigned
           twice, or read where its assignment does not dominate the
           read, stays an operand: rustc puts those in memory because
           LLVM's values are assigned once, and wasm's locals have no
           such limit (a read before any assignment, in code that cannot
           run, reads zeros).
         - Bodies: the stackifier's items as `block`/`loop`/`if`/`br`;
           a `switchInt` with one value as `if` on an equality, with more
           as `br_table` when its values are at most four entries apart
           on average in an `i32` (below the least wraps past the table),
           else as one `br_if` per value; a 128-bit one compares both
           halves. Moves and copies of operands, their fields, and
           constants (rustc's `eval_mir_constant` and
           `OperandRef::from_const`: `Evaluator::eval_mir_constant`);
           direct calls, arguments and results passed directly or as
           pairs; `return`; an assertion traps with `unreachable` when it
           fails, as the `panic` intrinsic does, and a call that does not
           return is followed by `unreachable`; a drop of a type without
           a destructor does nothing (rustc's `DropGlue(_, None)`).
         - An integer narrower than 32 bits is held extended to 32 bits
           as its signedness says (the harness checks Bluing's results
           are), so comparing or widening it needs nothing more.
         - What is not lowered yet is `lower::Unsupported`, naming what and
           the function: operators, casts and calls through pointers (the
           next commits), and everything in memory (step 5): a local that
           needs a place, arguments and results passed by pointer or
           cast, constants and pointers into memory, aggregates. The
           frame on the shadow stack comes with step 5 too, since every
           local that needs one needs step 5's places first. The driver
           calls code generation once all of it is lowered. (Step 5.6
           removed `Unsupported` once nothing reached it.)
         - The harness (`tests/run.rs`, `wasmi` with fuel bounding each
           call): a function called from the host takes and gives
           integers, `bool`s, `char`s or `()`, since rustc's Rust ABI on
           wasm32 returns a pair through a pointer where Bluing's returns
           two values; programs reduce other values to those (from step
           5.2, 128-bit integers and tuples of scalars are also given,
           each part by a wrapper of its own). rustc is
           the `rustc` on the path, the fixture oracle's. Results compare
           as values of their types, after Bluing's are checked to be
           extended. `tests/lower.rs` checks what is reported and that
           every function collected from `bluing-mir`'s test programs
           lowers to valid wasm or is reported.
      2. *(done)* **Integer, `bool` and `char` operators and casts**
         (`lower/rvalue.rs`), up to 64 bits: arithmetic wrapping (a
         narrow result extended again), division and remainder (MIR
         asserts against zero and overflow first), bitwise operators and
         `!` (`bool`'s as `eqz`), negation, comparisons signed or not as
         the type is, shifts by their amount (of any integer type, cast
         to the shifted one's) modulo the width. Checked arithmetic gives
         `(result, overflowed)`: up to 32 bits computed exactly in an
         `i64` and compared with the result wrapped; for 64 bits, the
         carry or borrow unsigned, the signs of operands and result
         signed, and for a product whether dividing it by one factor
         gives the other (dividing by 1 where that would trap, with
         `MIN * -1` overflowing). Integer casts extend as the source's
         signedness says, wrap, and extend a narrow target again;
         `bool` and `char` are integers. 128-bit operands, floats and
         pointers are still `Unsupported` (a shift by a `u128` amount
         compares it as a `u128` first). Runs: `tests/run/integers.blu`,
         every operator at the edges of each width, the overflow traps
         included.
      3. *(done)* **Floats** (`lower/float.rs`): arithmetic,
         comparisons and negation as wasm's instructions (IEEE 754,
         rounding to nearest); casts to integers saturating (`trunc_sat`,
         to `i32` then clamped for 8- and 16-bit targets), from integers
         and between floats rounding to nearest. `%` moved to step 4
         (2026-10-28, with the user): see there. Runs:
         `tests/run/floats.blu`, at NaN, the infinities, `-0.0`,
         subnormals, rounding and saturation; the harness compares
         floats by bits, NaNs alike (Rust leaves their sign and payload
         unspecified).
      4. *(done)* **128-bit integers and float `%`**, as two `i64`s, the low
         half first. rustc's wasm32 code computes some operations inline
         and calls `compiler-builtins` (or `libm`) for the rest; Bluing
         does the same, with ports of those routines at the pinned commit
         as wasm functions the compiler writes, added to the module when
         first called (`lower/builtins/`, `Functions::builtin`). Bluing's
         `std` has no intrinsics or primitive methods yet to write them
         in Bluing. Three commits (agreed 2026-10-28):
         1. *(done)* Inline operations (`lower/wide.rs`): addition and
            subtraction with the carry, their checked forms, bitwise
            operators, comparisons (the high halves', then the low
            halves' unsigned), `!`, negation, and casts to and from the
            other integers; switches on them (4.4.1). Shifts call
            `__ashlti3`, `__ashrti3` and `__lshrti3`
            (`builtins/shift.rs`, from `int/shift.rs`), with the amount
            (of any integer type, a 128-bit one's low half) modulo 128.
            A function cannot return a 128-bit integer before step 5:
            rustc's ABI returns one through a pointer, as Bluing's does;
            arguments are passed directly. Runs:
            `tests/run/wide.blu`, whose functions gave one half of a
            result until step 5.2 (they return 128-bit integers since).
            The fixture found the evaluator computing `i128`'s
            bounds with overflowing shifts (signed arithmetic, the
            known-panics lint's values and MIR printing), fixed and
            tested (`tests/mir/wide_constants.blu`,
            `reject_known_panics.blu`).
         2. *(done)* **Multiplication and division**: `__multi3` and
            `__muloti4` (`builtins/mul.rs`, from `int/mul.rs`; the
            latter gives its overflow as a third result where the source
            writes it through a pointer, since only Bluing's code calls
            builtins), unsigned checked multiplication as LLVM expands it
            on wasm32 (inline, three products by `__multi3`), and
            `__udivti3`, `__umodti3`, `__divti3`, `__modti3`
            (`builtins/div.rs`, from `int/udiv.rs` and `int/sdiv.rs`)
            over `u128_div_rem` (`builtins/trifecta.rs`, the trifecta
            division `compiler-builtins` uses on wasm, from
            `int/specialized_div_rem/trifecta.rs`). Ports are written
            with `builtins/asm.rs`'s 128-bit operations; where the
            compiled source calls a builtin (a variable 128-bit shift, a
            128-bit product), so does the port. Runs:
            `tests/run/wide_muldiv.blu`, each path of the
            multiplications and each branch of the division, and
            checksums over pseudo-random operands. The harness now fails
            a run that exhausts its fuel, which it had counted as a trap
            both sides share.
         3. *(done)* **Casts between 128-bit integers and floats, and
            float `%`**: `__floatuntisf`, `__floatuntidf`, `__floattisf`,
            `__floattidf`, `__fixunssfti`, `__fixunsdfti`, `__fixsfti`,
            `__fixdfti` (`builtins/conv.rs`, from `float/conv.rs`), a
            float-to-integer cast wrapped in the selects LLVM saturates
            with (`lower/float.rs`); `libm`'s generic `fmod` (`fmodf`,
            `fmod`: `builtins/fmod.rs` from `math/generic/fmod.rs`, its
            `reduction` a builtin of its own, and
            `builtins/modular.rs`'s `linear_mul_reduction` from
            `math/support/modular.rs`), over `builtins/ints.rs`'s `U`
            and `D` (`u32`/`u64`, `u64`/`u128`), whose `u128` products
            and divisions are 2.'s routines, as on wasm32 (moved from
            step 3 on 2026-10-28). Runs: `tests/run/wide_floats.blu`
            and `tests/run/float_rem.blu`, edges and rounding ties and
            each reduction path, and checksums over pseudo-random
            operands. Mutants that survive are unobservable: the
            conversions' out-of-bounds results (LLVM's selects replace
            them), `linear_mul_reduction`'s power-of-two branch below
            `U::BITS` (`fmod` reaches it only where it gives 0), and
            `shift_reduce`'s mask (a model of the algorithm finds no
            input `fmod` gives where it matters).
      5. *(done)* **Function pointers** (`lower/fn_ptr.rs`): a function
         made a pointer (`ReifyFnPointer`, or a constant pointing to a
         function's allocation) is its slot in the table, which
         `Functions::table_slot` gives from 1 in the order lowering
         reaches them (slot 0 empty, so no pointer is null), the
         instance the collector resolved; a safe pointer made `unsafe`
         is the same value. A call through one is `call_indirect` with
         rustc's `fn_abi_of_fn_ptr` (`abi.rs`; for the Rust ABI the
         same as an instance's of that signature). Comparing them
         compares slots, unsigned; raw pointers, addresses in memory,
         stay `Unsupported` until step 5, as do function pointers cast
         to integers or raw pointers. Runs: `tests/run/fn_ptrs.blu`;
         which of two functions orders first is each compiler's own,
         so ordering is run only against itself.

      A panic aborts, as rustc's under `panic=abort` on
      `wasm32-unknown-unknown`, with wasm's `unreachable` trap. The run
      harness was brought forward from part 5 on 2026-10-27, so that
      lowering is checked by running from the start.
   5. *(done)* **Lowering bodies: memory and aggregates**, in six commits
      (agreed 2026-10-28), each running under step 4's harness:
      1. *(done)* **The frame and places in memory**: each function's
         frame on the shadow stack for the locals that need a place
         (moved from step 4 on 2026-10-28: no local needs one before
         this step's places; `lower/frame.rs`: slots in local order,
         `__stack_pointer` moved down on entry and back at each return,
         16-aligned; an argument in memory stored from its parameters),
         places in linear memory (`lower/place.rs`: an address in a
         wasm local plus an offset and the alignment known there; loads
         and stores of a scalar or pair by layout, narrow integers
         loaded extended; fields; dereferences of thin pointers in
         operand locals or in memory), references and raw pointers to
         sized data (a place's address), thin pointer comparisons
         (unsigned) and casts (`lower/pointer.rs`: the same address).
         A constant's scalars are read one by one, an uninitialized one
         as rustc's poison (`ConstOperand::Scalars`). Runs:
         `tests/run/memory.blu`; addresses are each compiler's own, so
         what is read through pointers, their equality, alignment and
         the order of a value's fields are run, and enough calls of a
         function with a big frame that a frame not popped would
         overflow the stack. The front end does not take `&raw` yet;
         `&x as *const T` makes the same pointer.
      2. *(done)* **Arguments and results by pointer or cast**
         (`lower/call.rs`, rustc's `codegen_call_terminator`,
         `make_return_dest` and `codegen_argument`): a result passed by
         pointer is written to the destination's place, or to a slot of
         the frame an operand destination is loaded from; in the callee
         `_0` is the return pointer's place. An argument passed by pointer
         is a moved place's address, or a copy's in a slot; in the callee
         its place is the pointer. A value of at most 4 bytes in memory
         passed as an integer (`PassMode::Cast`) is its bytes, loaded and
         stored by parts so that none past it is touched
         (`place.rs`). Copies of values in memory are `memory.copy`
         (moved from 5.1 on 2026-10-28: these are the first values that
         live in memory). The frame (`frame.rs`) now grows as calls need
         slots, and its prologue and epilogues are placed once the body
         is lowered. MIR building moves a temporary into every argument
         and Bluing runs none of rustc's optimizations that make one a
         `copy`, so the copy of a place passed by pointer, which rustc's
         code makes for `copy` operands and constants alike, is first
         reached by constants in memory (5.4), whose runs test it. Runs:
         `tests/run/by_pointer.blu`; values in memory are read from
         integers through pointers until 5.3 builds aggregates; one case
         puts a value passed as an integer last in a frame, so that a
         byte written past it would change the caller's frame. The
         harness compares 128-bit integers and tuples of scalars
         returned, each part through a wrapper of its own in both
         modules; `wide*.blu` return 128-bit integers.
      3. **Aggregates**, in two commits (split 2026-10-28):
         1. *(done)* **Structs, tuples and arrays** (`lower/aggregate.rs`,
            rustc's `codegen_rvalue`): an aggregate stored into its place
            field by field (a field in memory copied), or built as values
            for an operand local, each field's values where its offset
            puts them (rustc's `OperandRefBuilder`); a single variant has
            no tag, and an uninhabited one aborts (`codegen_set_discr`).
            `[x; N]` fills memory (`memory.fill`) when the element is a
            constant integer whose bytes are all one value, or a byte,
            and is otherwise stored element by element in a loop. An
            all-uninitialized constant is written as zeros where rustc
            skips writing it (a refinement of poison, and none reaches
            codegen yet). Constructors called as functions have MIR:
            rustc's `build_adt_ctor` (`mono/shim.rs`, `_0 = Ctor(move
            _1, ..)`), built by the collector when it collects one
            (`MonoItems::ctors`) and compared with rustc's dump
            (`tests/mir/ctors.blu`). A body's owner is a `MirOwner`
            (rustc's `MirSource`): a HIR body owner, or a constructor,
            whose MIR only the collector, the too-big-types check, the
            driver's validation and code generation see. rustc prints an
            aggregate without fields as its name (`Unit`, `Empty`), as
            `Debug` does; Bluing's MIR printer now does too. Runs:
            `tests/run/aggregates.blu`, arrays read through pointers
            until indexing (5.5).
         2. *(done)* **Enums** (`lower/enums.rs`): tags written as
            rustc's `codegen_tag_value` and `codegen_set_discr` (the
            discriminant in the tag field, or a niche value; none for the
            untagged variant; an uninhabited variant aborts), into a place
            or into a value's scalars (a scalar no variant sets is
            poison, a narrow integer field re-extended where the enum's
            scalar has the other signedness, rustc's `transmute_scalar`);
            read as `codegen_get_discr` (`Discriminant`, always an
            `isize`): a direct tag cast as its signedness says (a `bool`
            unsigned), a niche decoded at the tag's width (up to 128 bits;
            a pointer an unsigned address) by each of rustc's forms: one
            niched variant by equality, niche values at one end of a
            valid range that does not wrap by one unsigned or signed
            comparison, else by the distance from `niche_start`.
            Downcasts give a place the variant's layout
            (`Layout::for_variant`, now in `bluing-ty` and shared with the
            interpreter); as in rustc's analysis, a local downcast to one
            of several variants is in memory, so values are only read
            whole. Runs: `tests/run/enums.blu`, with enums whose layouts
            (checked with rustc's `#[rustc_dump_layout(debug)]`) take
            each decoding; the general distance needs a range that wraps
            both ways (an inner `A = -100, B = 20` under 120 variants).
            Niche values at the start of a range that wraps unsigned (the
            signed `<=`) cannot arise from rustc's `Niche::reserve`,
            which only moves a wrapping range's start for one value (the
            equality form); that case shares its code with the signed
            `>=`. Two parts follow rustc but cannot be seen in a run, so
            mutating them goes unseen: re-extending a narrow field whose
            enum scalar has the other signedness (such a scalar is only
            stored, passed or read through a field in memory, never
            compared or cast whole), and a direct tag's signedness in its
            cast to `isize` (a tag is held extended as its own type says,
            and widening to 32 bits changes nothing).
      4. *(done)* **Global memory**: constants in memory, statics and
         promoted references are placed in linear memory as code first
         points into them (`memory.rs`'s `MemoryLayout`, threaded through
         lowering next to `Functions`), with what they point to; when
         every function is lowered, `write_memory` gives the functions
         their pointers in data point to their table slots, then writes
         the data segments, pointers relocated (to an allocation's
         address plus the stored offset, or a function's slot), and sizes
         the memory. A pointer constant is its allocation's address plus
         its offset (one without provenance, its address); a constant in
         memory is a place in global memory, copied where it goes, and
         copied to a slot when passed by pointer (rustc's copy of a
         constant argument, which 5.2's code now reaches). Statics are
         their evaluated memory, mutable ones written in place.
         Uninitialized bytes are written as zeros (none is read). Runs:
         `tests/run/globals.blu`, pointers into the middle of
         allocations among them.
      5. *(done)* **Arrays, slices and `&str`**: a place has the
         metadata of an unsized one (a slice's or `str`'s length in a
         wasm local, rustc's `llextra`), which a wide pointer's deref
         gives, a reference to it pushes, and an unsized last field
         keeps; `lower/index.rs` projects elements as rustc's
         `codegen_place`: a local's index moves the address, a constant
         one (from the start, or from the end of the length) is an
         offset, a subslice of a slice is shorter by what it leaves out.
         Unsizing pushes the array's length behind both pointee types'
         last fields (rustc's `unsized_info`; `Evaluator::lockstep_tails`,
         now shared with the interpreter); `PtrMetadata` is a wide
         pointer's second value; a cast of a wide pointer to a thin one
         keeps the address; wide pointers compare as rustc's
         `codegen_wide_ptr_binop` (both parts equal; by address, then by
         length). String literals are pointers into global memory (5.4)
         with their length. Runs: `tests/run/slices.blu`, with `std`'s
         slice and `str` equality. The fixture found the MIR validator
         rejecting a slice pattern's last element (`[.., a, b]`):
         rustc's checks a constant index from the end against `offset <=
         min_length` (fixed, `tests/mir/slice_ends.blu`). With this, every
         function collected from `bluing-mir`'s test programs lowers
         (`tests/lower.rs` asserts it); what is left `Unsupported` is
         drop glue, which no type needs before `Drop` (milestone 6), and
         calls of intrinsics besides `panic`, which `std` has none of.
      6. *(done)* **The driver**: `bluing::check` generates the module of
         a crate whose checking and collection found no errors (as rustc
         generates code only then) and returns it in `Checked::module`,
         kept only if lints denied afterwards add no error. Its functions
         other crates could use are exported by their paths, with the
         memory. `blu check` runs it all, as the fixture oracle's
         `rustc --emit=obj` does; `blu build [-o <out.wasm>]` writes the
         module, by default as the root's name with `.wasm` in the
         current directory, as `rustc main.rs` names its output (decided
         2026-10-29). Lowering cannot fail any more: nothing reaches
         `Unsupported`'s last two cases, so they became assertions with
         their reasons (drop glue comes with `Drop`; `panic` is `std`'s
         only intrinsic) and `Unsupported` was removed (decided
         2026-10-29), instead of a report no program could trigger. No
         `subset_*` fixture pinned code generation. Every check of a
         crate in the tests asserts it has a module exactly when it has
         no errors, and that the module validates, so every accepted
         fixture is compiled; `crates/bluing/tests/build.rs` runs one,
         and `crates/bluing-cli/tests/cli.rs` the command. The gate is
         the diagnostics at their lint levels (a deny-by-default lint a
         fixture allows is no error). Compiling `std`'s own roots found
         them made with no generic arguments where rustc's
         `Instance::mono` gives the identity arguments with lifetimes
         erased: a reachable method of an impl with a lifetime parameter
         was then another instance than its calls (fixed,
         `tests/mono/lifetime_roots.blu`). Compiling every fixture found
         two more. `instance::monomorphize` and `resolve` kept type
         checking's region variables (and those resolution unifies an
         impl's lifetimes with), so one method called from several places
         was several instances; they now erase lifetimes, as rustc's
         `instantiate_mir_and_normalize_erasing_regions` and
         `Instance::try_resolve` do (`tests/mono/region_instances.blu`). A
         borrowed zero-sized argument has a slot and nothing to store in
         it, as rustc's `arg_local_refs` (`tests/run/by_pointer.blu`).

   Drop glue (rustc's drop shims) is not part of this: no type needs
   dropping until `std` has `Drop` (milestone 6), so the collector's
   drop uses find nothing, and the shims, with the ported drop loop over
   a slice's elements, land with `Drop`.
5. **Running scripts**: the host interface for running a script's `main`,
   and fixtures that run under both compilers and compare their output
   (part 4 already runs single functions and compares their results).
   Decided 2026-10-29: a script is a WASI preview 1 command ("Hosts"),
   and rustc's `wasm32-wasip1` output is the oracle for everything that
   runs; `blu run` runs on wasmi (a regular dependency now; wasmtime comes
   with milestone 9's desktop host). Three commits:
   1. *(done)* **Host imports and the WASI host.** `std` declares
      imports as Rust's `wasi` crate does, `#[link(wasm_import_module =
      "...")] unsafe extern "C" { ... }` (without the attribute, rustc's
      module `env`), allowed in library mode only: the syntax check
      (`subset.rs`'s `is_std_import_block`) takes only `unsafe extern
      "C"` blocks of functions without generics or bodies, and scripts
      keep the FFI error. A function of such a block is a HIR `Function`
      with `foreign` (`lower/foreign.rs`), unsafe unless marked `safe`;
      its signature has `Abi::C` (`FnSig::abi`, which relating,
      unification and printing respect: `unsafe extern "C" fn(u32) ->
      !`), and collecting signatures allows only scalars, `()` and `!` in
      it (WASI's functions have nothing else; the C ABI of aggregates
      waits for an import that needs one). The collector does not collect
      foreign functions (rustc's `should_codegen_locally`, and its root
      collector skips them) but records those used as
      `MonoItems::imports`, since Bluing has no linker; codegen numbers
      them first (`Functions`), as wasm does, and imports each by its
      name with the wasm signature of the C ABI (`abi.rs`'s
      `compute_c_abi_info`, rustc's `callconv/wasm.rs` for scalars: a
      128-bit result by a return pointer). `std` gains `process::exit`
      (`sys::exit`: WASI's `proc_exit`, as wasi-libc's `exit`) and
      `process::abort` (the new `abort` intrinsic, `unreachable`, as
      rustc's on wasm). The new crate `bluing-wasi` implements on wasmi
      the `wasi_snapshot_preview1` functions Bluing's and rustc's modules
      import (`proc_exit` as wasmi's exit status, `fd_write` to captured
      or inherited stdout and stderr, `environ_get` and
      `environ_sizes_get` empty), tested on modules written with Bluing's
      encoder; any other import fails instantiation by name.
      `tests/run.rs` compiles rustc's side for `wasm32-wasip1` (a
      `cdylib`, whose imports are those four) and links both modules to
      the host, so a run's outcome is a result, a trap, or an exit status
      (`tests/run/process.blu`; breaking `sys::exit` fails it).
   2. *(done)* **Binary crates.** `Options::crate_type` (`CrateType::Bin`,
      `Lib`; `bluing_hir::CrateKind::Script` carries it), as rustc's
      `--crate-type`: the driver's default is `Lib`, as the fixture oracle
      compiles; `blu check` and `blu build` take `--crate-type bin|lib`
      and default to `bin`, as `rustc main.rs`; fixtures say `// options:
      bin`, and `tests/mono` programs `// crate-type: bin`. The entry is
      rustc's `resolve_main` and `entry_fn` (`resolve/entry.rs`: `main` in
      the crate root's value namespace, an imported one too, else E0601
      `no-main` at the end of the root file, without rustc's notes); its
      type is checked as `check_main_fn_ty` (`bluing-typeck/src/entry.rs`:
      E0752, `Termination` with E0277, E0580, E0131, E0646, the last four
      but E0277 as `main-signature`). `std` gains
      `process::{Termination, ExitCode}` (impls for `()` and `ExitCode`;
      `!`, `Infallible` and `Result<T, E: Debug>` wait for milestone 6,
      and the solver's `std_impls_pending` makes a `main` returning `!`
      or `Result` `not-yet-supported`) and `#[lang = "start"]
      rt::lang_start`, with rustc's signature: it calls `main`, reports,
      and exits with the status when it is not 0, which wasi-libc's
      `_start` does after rustc's entry wrapper returns (Bluing has no
      libc); without the closure and `dyn` rustc's uses (milestone 7),
      which nothing observes. Changed from the plan: `ExitCode`'s
      `From<u8>` waits for `From` (milestone 6), and its `SUCCESS` and
      `FAILURE` are `std`'s constants, which scripts cannot evaluate yet
      (milestone 6, `subset_exit_code_constants`): until then a script
      ends with another status through `process::exit`, and `std`'s
      `report` for `()` writes `ExitCode(0)`. An executable exports
      nothing by path: rustc's `reachable_set` keeps only items marked
      `#[no_mangle]` or `#[export_name]` there (`any_library`), which
      scripts cannot write; the collector adds `main` and
      `lang_start::<T>` (`push_extra_entry_roots`,
      `mono::collector::entry`), and statics stay roots, as rustc's
      (`tests/mono/executable.blu`). Codegen writes the entry wrapper
      (`maybe_create_entry_wrapper`) as WASI's `_start`
      (`lower/entry.rs`), calling `lang_start::<T>(main, 0, null, 0)`;
      the module exports `_start` and `memory` (rustc's also exports
      wasi-libc's `__main_void`, which no host calls). Runs:
      `crates/bluing/tests/scripts.rs` builds each `tests/scripts/*.blu`
      as a binary with both compilers and runs `_start` on `bluing-wasi`;
      exit status, trap and stdout must agree, and match the file's `//
      exit: N` or `// trap` line. Until panic messages (they need `fmt`),
      rustc's stderr is not compared and Bluing's must be empty.
   3. *(done)* **`blu run`**: `blu run [--allow-unsafe] <main.blu>`
      checks the script as an executable (only: `--crate-type` is not
      taken, as `cargo run` runs binaries) and runs its `_start` on wasmi
      with `bluing-wasi`'s functions and the real stdout and stderr
      (`bluing-cli/src/run.rs`; wasmi is a regular dependency now, with
      its `auto-dispatch`), writing no file: the script's exit status is
      `blu`'s (its low 8 bits, as Unix keeps it); a trap is reported by
      its kind (`unreachable` as "panicked or aborted", stack exhaustion
      as itself) with status 134, as `wasmtime` and a native
      `panic=abort` program (SIGABRT) give. A script with errors does not
      run (status 1). CLI tests. With this, milestone 4 is done.

## Milestone 5: borrow checking

Borrow checking is rustc's `rustc_borrowck` on the MIR after promotion
(rustc's `mir_promoted`), with the dataflow of `rustc_mir_dataflow`,
ported function by function at the nightly Bluing follows. Both live in
`bluing-mir` (`dataflow/` and `borrowck/`), not a crate of their own:
evaluating a constant needs its body borrow checked first, as rustc's
`mir_drops_elaborated_and_const_checked` taints a body borrow checking
rejected, and the evaluator is `bluing-mir`'s. Errors keep rustc's
primary span and message (Bluing has no labels or notes); which errors
are reported, after rustc's deduplication, must be rustc's.

Split on 2026-10-29, in four parts:

1. **Moves, initialization and mutability**: everything in
   `rustc_borrowck` that does not need regions or borrows. Until part 3,
   access conflicts with borrows (`check_access_for_conflict`) are not
   checked, so programs rustc rejects for them are still accepted (as
   before milestone 5). Four commits:
   1. *(done)* **The dataflow framework** (`bluing-mir/src/dataflow/`): rustc's
      `Analysis` (bottom value, start block, early and primary
      statement and terminator effects, call return and `switchInt` edge
      effects), forward iteration to a fixpoint in reverse postorder, the
      results cursor and `visit_results`, a dense bit set, and move data
      for any filter (`MoveData::gather_moves`: move paths, moves, inits
      and their location and path maps, `rev_lookup` with rustc's
      `LookupResult::Parent(Option<_>)`). `MaybeInitializedPlaces`,
      `MaybeUninitializedPlaces` and `EverInitializedPlaces` with rustc's
      options. Drop elaboration and const checking's qualif dataflow
      (`check_consts/resolver.rs`, rustc's `FlowSensitiveAnalysis`) move
      onto it from their own fixpoints, unchanged in behavior. Backward
      analyses come with liveness (part 2).
   2. *(done)* **Moves and initialization** (`bluing-mir/src/borrowck/`): the
      borrow checker's visit (`MirBorrowckCtxt`, in reverse postorder,
      over the uninitialized and ever-initialized states), with
      `consume_operand`, `consume_rvalue`, `mutate_place`,
      `check_if_full_path_is_moved`,
      `check_if_path_or_subpath_is_moved` and
      `check_if_assigned_path_is_moved`; `report_use_of_moved_or_uninitialized`
      with `get_moved_indexes` and rustc's buffering: a use of a moved
      value (E0382, `moved`), of a possibly uninitialized one (E0381,
      `uninitialized`). Call arguments carry their spans in MIR (rustc's
      `Spanned<Operand>`), where rustc reports a moved argument. The
      `mir_borrowck` query (`Evaluator::mir_borrowck`): the driver checks
      every body after evaluating constants and statics (rustc evaluates
      them while checking items, then borrow checks every body); a body it
      rejected is tainted, so evaluating it fails without more errors, and
      the known-panics lint skips it. rustc's `Assignment` action
      (assigning to a field of a type with a destructor) waits for `Drop`.
      Known difference: E0381 says "is possibly-uninitialized" where
      rustc's HIR `ConditionVisitor` finds the place left uninitialized
      only by a later `match` arm and rustc says "isn't initialized" (the
      code and position are rustc's).
   3. *(done)* **Move errors**: `check_movable_place` (out of a reference or raw
      pointer, E0507; out of an array or slice by index, E0508; out of a
      type with a destructor, E0509, which waits for `Drop` in milestone
      6), rustc's grouping of them by the binding's match place (MIR
      records `opt_match_place` for each binding, as rustc's
      `VarBindingForm`: parameters, `let`, `let ... else`, `if let` and
      `match` arms, set by `place_into_pattern`), all as `move-out`, with
      rustc's messages (`BorrowedContentSource`, statics, guards); the
      moves in promoted constants. rustc's skipping of types with an
      incoherent `Copy` impl never applies: such a crate has errors and
      is not borrow checked.
   4. *(done)* **Mutability**: `check_access_permissions` and `is_mutable`:
      assigning twice to an immutable variable (E0384), assigning through
      or to what is not mutable (E0594), borrowing it mutably (E0596),
      all as `mutability`, with rustc's buffering of mutable-borrow
      errors by span; `used_mut`, `gather_used_muts` and the `unused_mut`
      lint. `access_place` checks permissions only: its depth
      (`AccessDepth`), activations of two-phase borrows and the conflict
      check come with borrows (part 3). MIR records how each user variable
      is bound (`BindingForm`: a pattern's `Var` with its match place, or
      rustc's `ImplicitSelf` for `self`, `mut self`, `&self` and
      `&mut self`; `self: Type` is a `Var`), as `can_be_made_mutable`
      needs. With this, part 1 is done.
2. **Regions**: rustc's NLL region checking (`nll.rs`, `renumber.rs`,
   `universal_regions.rs`, `type_check/`, `region_infer/`,
   `diagnostics/region_errors.rs` and what they call in `rustc_infer`
   and `rustc_trait_selection`). Until part 3, programs rustc rejects
   only for borrow conflicts are still accepted: a borrow's region is
   inferred here, but nothing checks accesses against it, so E0515
   (returning a reference to a local, which rustc reports from
   `conflict_errors.rs`) and E0597 come with borrows. Split on
   2026-10-29 into eight commits:
   1. *(done)* **Lifetime parameters as rustc's**: elided lifetimes in
      impl headers are generic parameters of the impl (rustc's fresh `'_`
      parameters), where `Region::Anon` numbered them outside the
      generics: `bluing_hir`'s `resolve_bound_vars`
      (`resolve/bound_vars.rs`, after name resolution) appends one to
      the impl's HIR generics per elided lifetime, the trait reference's
      first, and lowering the header takes them in order. A function's
      late-bound lifetimes (rustc's `is_late_bound_map`, computed there
      too: in the inputs outside projections, not in a where clause or
      bound, not only in the output; `Hir::late_bound`) are not generic
      parameters (`generics_of` leaves them out) but bound by its
      signature with its elided ones (`Region::Bound` with a
      `DebruijnIndex` and `BoundRegion`, the late-bound first;
      `bluing-ty/src/binder.rs`); in the function's body they are free
      (`Region::LateParam`, rustc's `liberate_late_bound_regions`).
      Function pointer types bind their elided lifetimes the same way,
      and erasing regions keeps the lifetimes a type binds itself.
      Type checking instantiates a signature's bound lifetimes with new
      region variables at each use. Lifetime arguments for a function
      with late-bound lifetimes are rustc's E0794 (`generic-args`) or the
      `late_bound_lifetime_arguments` lint (in a method call, or giving
      each early-bound lifetime one, then used for them); an impl's
      method must have its trait's number of early-bound lifetimes
      (E0195, `trait-impl`, `bluing-typeck/src/impl_regions.rs`).
   2. *(done)* **Higher-ranked function pointers**: a function item
      reifies with its late-bound lifetimes bound by the pointer type
      (`fn_item_sig`, anonymized as rustc's `anonymize_bound_vars`), and
      the coercions rustc leak-checks (`ForceLeakCheck::Yes`: from a
      function item or pointer to a function pointer) relate the two
      types again for their lifetimes (`bluing-typeck/src/leak_check.rs`:
      the subtype's binder instantiated with new lifetimes and the
      supertype's with placeholders, `Region::Placeholder`, in a new
      universe, as rustc's `TypeRelating::binders`) and run rustc's leak
      check on what that adds (strongly connected components,
      `bluing_base::scc`): a coercion that fails it is E0308
      (`type-mismatch`), and a failed coercion is reported as the
      coercion's error, not retried as equality. Types print function
      pointer binders as rustc does (`for<'a> fn(&'a u8)`). Runtime MIR
      gains rustc's `Subtyper` (`transform/runtime/subtyper.rs`):
      `CastKind::Subtype` where an assignment's value is of a subtype of
      its place's type, and bodies have a `MirPhase`, so the validator
      allows subtyping before runtime MIR and equality after (a call's
      arguments and an aggregate's fields allow subtyping in both, as
      rustc's). Explicit `for<..>` binders stay not supported: on
      function pointer types they add nothing elision cannot write
      but naming, and on bounds they need higher-ranked trait bounds,
      which come with closures (milestone 7).
   3. **User type annotations in MIR**: type checking records canonical
      user types (rustc's `user_provided_types`: `UserType::Ty`, and
      `TypeOf` for paths with their arguments); THIR carries them
      (`PatKind::AscribeUserType`, `ValueTypeAscription`, `user_ty` on
      ADT expressions, constants and function items); MIR building
      gives `user_type_annotations`, local declarations' user types,
      `AscribeUserType` statements and constants' and aggregates' user
      types, printed as rustc prints them (`rustc-mir.py` keeps them).
   4. **Universal regions and renumbering**: outlives bounds (`'a: 'b`,
      `T: 'a`) become predicates (`RegionOutlives`, `TypeOutlives`), and
      ADTs get rustc's inferred outlives predicates (RFC 2093,
      `inferred_outlives_of`); `UniversalRegions` (`'static`, early-bound
      parameters, liberated late-bound ones, the signature's types),
      `renumber_mir` of the body and its promoted constants, and
      `UniversalRegionRelations` with the implied bounds of the inputs
      and output and the outlives where clauses
      (`free_region_relations.rs`). `crates/bluing-mir/tests/nll`
      compares with rustc's `-Zdump-mir=nll` (`rustc-nll.py`), section
      by section as later commits fill them: here the free region
      mapping.
   5. **The MIR type checker**: rustc's `TypeChecker` over every
      statement, rvalue, terminator and local, relating types through
      `relate_tys` (NLL type relating, instantiating higher-ranked
      types with placeholders and existentials), user type ascription,
      proving predicates and normalizing, the inputs and output,
      promoted constants, collecting outlives constraints with their
      locations and categories, type tests and universes
      (`MirTypeckRegionConstraints`). The NLL tests compare the
      outlives constraints.
   6. **Liveness**: `LocalUseMap` and `trace` (use-live and drop-live
      locals, drop liveness through `MaybeInitializedPlaces` and
      `dropck_outlives`), the liveness constraints. rustc's NLL
      liveness is this worklist over uses, not a dataflow analysis, so
      the dataflow framework gains no backward direction (rustc's
      `MaybeLiveLocals` serves passes Bluing does not have). The NLL
      tests compare the live points.
   7. **Region inference**: `RegionInferenceContext` (the constraint
      graph and its SCCs, `handle_placeholders.rs`, region values,
      propagation, type tests through `rustc_infer`'s outlives
      `verify` bounds, universal regions and placeholders checked),
      giving `RegionErrors`. The NLL tests compare the inferred region
      values.
   8. **Region errors**: `report_region_errors`: "lifetime may not live
      long enough" with `best_blame_constraint`'s span, E0521 (borrowed
      data escapes), E0621 (explicit lifetime required), E0309/E0310
      (a parameter type may not live long enough), and higher-ranked
      errors ("one type is more general than the other", "not general
      enough"), with rustc's deduplication. A body with region errors
      is tainted as for part 1's errors.
3. **Borrows**: the borrow set, the `Borrows` dataflow killing borrows
   where their region ends, `places_conflict`, access conflicts (E0499,
   E0502, E0503, E0505, E0506, E0510, E0597, E0716, E0713), two-phase
   borrows, invalidation at exit; region scopes verified against rustc's
   fixtures for them (milestone 4, part 1).
4. **Drops in constant contexts**: rustc's `check_live_drops` on
   drop-elaborated MIR with the `NeedsNonConstDrop` qualif, so a
   constant context dropping a value whose destructor may not be `const`
   is E0493, where Bluing reports `not-yet-supported` today
   (`bluing-typeck/src/const_check.rs`).

## Testing

- **The rustc oracle.** Each file in `crates/bluing/tests/fixtures` is a
  small crate (one or more files) with a header stating which diagnostics
  Bluing must report and whether rustc accepts it (and optionally
  `// options: allow-unsafe`), compiled to an object file for
  `wasm32-unknown-unknown` like Bluing's output (code generation runs the
  lints MIR passes report, which `--emit=metadata` skips). The test runs both
  compilers on every fixture. It also enforces the subset rule directly: a
  fixture Bluing accepts and rustc rejects fails, whatever its header says.
  Fixtures named `subset_*` cover valid Rust that Bluing reports as
  unsupported.
- **Resolution targets.** `crates/bluing-hir/tests` checks what names
  resolve to, in signatures and bodies, not only that they resolve.
- **Type checking results.** `crates/bluing-typeck/tests` checks the types,
  method resolutions and adjustments recorded for bodies, which later
  phases rely on.
- **Warnings and lints.** A fixture's `// bluing:` line writes a warning
  as `warning(code)`; warnings do not make Bluing reject a program.
  `crates/bluing/tests/lints.rs` checks the lints Bluing implements (their
  levels and groups) and rustc's lint groups against `rustc -W help`.
- **MIR against rustc's.** Each program in `crates/bluing-mir/tests/mir`
  names items whose MIR must print exactly as rustc's built MIR of the same
  program, which `tests/mir/rustc-mir.py` produces with a nightly rustc of
  the version Bluing follows (`RUSTC=...`). Printing small programs and
  comparing is also how differences in type checking's shape are found.
- **Runs against rustc's.** `crates/bluing-codegen/tests/run.rs` calls
  single functions of a program, and `crates/bluing/tests/scripts.rs`
  runs executables' `_start`, each compiled by Bluing and by rustc for
  `wasm32-wasip1`, on wasmi with `bluing-wasi`'s WASI functions: results,
  traps, exit statuses and output must agree.
- Behavior that rustc decides was checked against rustc 1.98 while writing
  the resolver; when in doubt, add a fixture rather than reasoning about it.

## Roadmap

1. **Syntax and subset checking.** *(done)* `blu check` parses and enforces
   the subset rules.
2. **Name resolution and HIR.** *(done)* All items and their signatures, the
   module tree, imports and visibility, and the start of `std`. See
   "Milestone 2 scope".
3. **Type checking.** *(done)* In four parts; see "Milestone 3: type
   checking".
4. **MIR, constant evaluation and wasm codegen** *(done)* for integer and
   struct code; first runnable scripts, verified against rustc. See "Milestone 4:
   MIR, constant evaluation and codegen".
5. **Borrow checking**: moves and initialization (on the move paths and
   initialization dataflow drop elaboration brings in milestone 4), then
   regions and NLL. In four parts; see "Milestone 5: borrow checking".
6. **Standard library** in Bluing: `Vec`, `String`, `Option`, `Result`,
   `Box`, `Rc`, `RefCell`, iterators.
7. **Closures, `dyn Trait`, `impl Trait`.**
8. **Async**: state-machine lowering and the host executor interface.
9. **Host embedding**: a derive macro for host bindings, hot reload, and the
   two hosts: the browser (compiler in a web worker) and native desktop
   (compiler linked in, scripts run on wasmtime or wasmi).
