# Working on Bluing

Read [DESIGN.md](DESIGN.md) first. It is the canonical record of scope,
decisions and the roadmap; update it when a decision changes.

## Rules

- **No technical debt to get something working sooner.** This is absolute.
  If the right way is slower, slow down and do it the right way. No stubs
  presented as done, no special cases standing in for the general mechanism,
  no "fix later" hacks. When something genuinely has to wait, say so
  explicitly in DESIGN.md or a tracked issue, not only in a code comment.
- **Source files stay around 500 lines or less.** Split by responsibility
  before a file grows past that, rather than after.
- **The subset rule is the spec.** Every accepted program must be valid Rust
  that means the same thing. When unsure what Bluing should do, rustc's
  behavior (stable, NLL) is the answer; for `unsafe` code, Miri's.
- Behavior changes come with tests. Language behavior is tested against rustc
  where possible: add a fixture to `crates/bluing/tests/fixtures` (see
  "Testing" in DESIGN.md) rather than guessing what rustc does.

## Where things stand

The roadmap in DESIGN.md marks what is done. As of 2026-10-27: milestones 1
to 3 and parts 1 and 2 of milestone 4 (THIR, region scopes and MIR
building, in `bluing-mir`) are done, and steps 1 to 6 of part 3 (lint
levels, attributes and MIR source scopes; layout; the interpreter, in
`bluing-mir/src/interpret/`; promotion, in `bluing-mir/src/transform/`;
runtime MIR with drop elaboration, in `transform/runtime/` and
`transform/elaborate/`; the known-panics lint, in `known_panics/`);
**next is step 7 of part 3, constants in types and patterns** ("Milestone
4" in DESIGN.md). Until then constants whose value type checking needs are
not supported yet; DESIGN.md lists them. Lints are diagnostics with a `bluing_base::lint::Lint`, whose levels
`bluing_hir::lint` applies last ("Lints and attributes" in DESIGN.md);
attribute checks are `bluing-syntax/src/attrs/`. The trait solver is `crates/bluing-typeck/src/traits/`; operators
are `ops.rs` and `ops_overloaded.rs` there, coercions `coerce/`, casts
`cast.rs`, const checking `const_check.rs`, region variables `infer/` and
`relate.rs`, layouts `layout.rs` (from `bluing-ty/src/layout/`). Derives
generate impl source in
`crates/bluing-hir/src/lower/derive/`. `std`'s generated impls come from
`crates/bluing-std/build/generate.rs`.

### MIR

- MIR (`bluing-mir/src/mir/`) is built from THIR (`build/`) as rustc's
  `rustc_mir_build` builds it, function by function; keep it that way.
  Borrow checking (milestone 5) must agree with NLL, which depends on
  MIR's exact shape.
- `crates/bluing-mir/tests/mir` holds programs whose MIR must print as
  rustc's; `tests/mir/rustc-mir.py` gives rustc's, with
  `RUSTC=~/.rustup/toolchains/nightly-2026-05-28-x86_64-unknown-linux-gnu/bin/rustc`.
  When changing type checking or MIR building, compare new programs this
  way: it is how shape differences in type checking were found.
- Type checking tells lifetimes apart as rustc's region variables
  (`Region::Infer`), because reborrows and coercions in MIR depend on it;
  final types erase them.
- Where MIR needs something type checking did not record, record it in
  `TypeckResults` as rustc's typeck results do, rather than recomputing it.
- After building, MIR goes through rustc's passes up to borrow checking
  (`transform/`: `SimplifyCfg`, required constants, promotion), then
  those after it up to the known-panics lint (`transform/runtime_mir`,
  drop elaboration among them; `tests/runtime` compares with rustc's
  `rustc-mir.py --runtime`). Promotion
  may evaluate constants, so the evaluator owns every body's MIR and
  promotes each when first needed (`interpret/bodies.rs`), as rustc's
  queries do. `crates/bluing-mir/tests/promoted` compares MIR after
  promotion with rustc's (`rustc-mir.py --promoted`).

## How the compiler fits together

`bluing` (the driver, `crates/bluing/src/lib.rs`) runs the phases in order:

1. `bluing-syntax`: parse with rust-analyzer's parser, subset and attribute
   checks.
2. `bluing-hir`: module tree and item lowering (`lower/`), name resolution
   (`resolve/`), body lowering with local names resolved (`body/`).
3. `bluing-ty`: types, generics and every item's signature, impl checks.
4. `bluing-typeck`: well-formedness of items (`wf.rs`), then inference and
   checking of bodies (`pat/` for patterns, `traits/` for the trait
   solver), then exhaustiveness and refutability on the final types
   (`exhaustive/`).
5. `bluing-mir`: region scopes (`scope/`), THIR (`thir/`) and MIR
   (`build/`, `mir/`) of each body without errors; the driver validates
   every body's MIR and simplifies it, then the evaluator const checks
   (`check_consts/`) and promotes (`transform/`) every body and evaluates
   constants and statics (`interpret/`); then each body is lowered to
   runtime MIR (`transform/runtime_mir`), where the known-panics lint runs
   (`known_panics/`), all of it validated too.

`bluing-std` embeds the standard library's Bluing sources; `bluing-base`
holds file ids and the one list of diagnostic codes.

## Working practices

- **Not supported yet is not an error.** Valid Rust that Bluing cannot
  check yet must report `not-yet-supported`, never a false error (a missing
  coercion is not a type mismatch, a method from `std` that does not exist
  yet is not "no method found").
- **Ask rustc before implementing a rule.** When unsure how rustc behaves,
  write a tiny file and compile it with
  `rustc --edition 2024 --crate-type lib --emit=obj --target wasm32-unknown-unknown`
  (code generation, so MIR lints run too),
  then encode the answer as a fixture.
- **Fixtures move as features land.** `accept_*` fixtures use only what is
  implemented; constructs from later milestones go in `subset_*` fixtures,
  which pin them as not supported yet. When a feature lands, move its cases
  from `subset_*` into `accept_*`/`reject_*`.
- **Verify multi-file edits.** After an edit touching several files (and
  after `cargo fmt` reflows code), check every intended change landed; a
  test for each hook is the reliable way.

## Checks

CI runs these; run them before committing:

```bash
cargo fmt --all --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo build -p bluing --target wasm32-unknown-unknown --locked
```
