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

The roadmap in DESIGN.md marks what is done. As of 2026-10-28: milestones 1
to 3 and parts 1 to 3 of milestone 4 are done: THIR, region scopes and
MIR building (`bluing-mir`); lint levels and MIR source scopes; layout;
the interpreter (`bluing-mir/src/interpret/`); promotion
(`transform/`); runtime MIR with drop elaboration (`transform/runtime/`,
`transform/elaborate/`); the known-panics lint (`known_panics/`); and
step 7, constants evaluated where types, discriminants and patterns need
them. Part 4, wasm codegen, is split into five steps in DESIGN.md; step 1
(effective visibilities, the reachable set, the collector, types too big
for wasm32) and step 2 (the ABI, the encoder, linear memory, in
`bluing-codegen`) are done. **Next is step 3, the stackifier** (see
"Part 4 (wasm codegen)" below). What is not supported yet is listed in
DESIGN.md and pinned by `subset_*` fixtures. Lints are diagnostics with a `bluing_base::lint::Lint`, whose levels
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
  may evaluate constants, so each body is built (`Queries::mir_built`) and
  promoted (`interpret/bodies.rs`) when first needed, as rustc's queries
  do. `crates/bluing-mir/tests/promoted` compares MIR after
  promotion with rustc's (`rustc-mir.py --promoted`).

### Constants in types (step 7)

- Anonymous constants are bodies (`BodyOwner::AnonConst`,
  `bluing-hir/src/body/anon.rs`); types hold them as `Const::Unevaluated`
  until normalizing evaluates them through `bluing_ty::ConstEval`, which
  `bluing_mir::Queries` (`bluing-mir/src/queries.rs`) implements: it type
  checks and builds bodies when first needed, and owns the evaluator's
  state. Anything that normalizes or asks for layouts takes a
  `&mut dyn ConstEval` next to the `TyCx`.
- Discriminants (step 7.2) are anonymous constants too
  (`AnonConstKind::Discriminant`), lowered while collecting
  (`bluing-ty/src/discriminants.rs`) and evaluated when asked: read them
  only through `TyCx::discriminants` / `discriminant_for_variant` with the
  provider, never cache them elsewhere. Their item checks (E0370, E0081)
  are `bluing-typeck/src/enums.rs`; a cast of a variant names the written
  discriminant as a MIR constant (`ConstDef::Anon`).
- Exhaustiveness (7.3.1) is rustc's `check_match`, on THIR:
  `Queries::thir_body` builds THIR once for a body whose type checking
  found no errors, `Queries::check_match` checks it
  (`bluing-mir/src/thir/check_match.rs`, with the usefulness algorithm in
  `bluing-mir/src/pattern_analysis/`), and `mir_built` needs both to
  succeed. The driver runs `check_match` on every body after type checking
  them all. A pattern THIR could not lower (an empty range, E0030, or a
  constant not supported yet) is `PatKind::Error`, reported when THIR is
  built. Range patterns follow rustc's `lower_pattern_range`
  (`thir/build/range.rs`); E0029 stays in type checking (`pat/range.rs`).
- Constants in patterns (7.3.2, 7.3.3) are rustc's `const_to_pat`
  (`bluing-mir/src/thir/build/const_to_pat.rs`): a literal or evaluated
  constant becomes a valtree (`interpret/valtrees.rs`), then a pattern,
  with rustc's structural match checks (`StructuralPartialEq`, which
  `derive(PartialEq)` writes, and the type's `PartialEq`). THIR building
  evaluates through `Queries`, so cycles go through `thir_body`. `std`
  implements `PartialEq`/`Eq` for `str` and slices
  (`bluing-std/library/cmp/slices.blu`); a bound waiting for impls `std`
  still lacks is `Solver::holds_unless_std_pending`. `i8::MIN` in
  `subset_patterns_later` waits for milestone 6.
- Unstable `std` items are marked `#[unstable(feature = "...")]`; name
  resolution reports scripts naming them
  (`bluing-hir/src/resolve/stability.rs`), but in derive expansions that
  allow the feature (`Hir::internal_unstable`).
- Known differences left by step 7, in DESIGN.md: trivial constants get
  MIR in Bluing (rustc's `trivial_const` gives none), E0732 is
  "unsupported", E0282 points at the initializer where rustc points at the
  `let` binding, and a constant whose pattern needs itself is E0391
  "building THIR for" (rustc: "checking if `A` is a trivial const").

### Part 4 (wasm codegen)

- The split is decided (DESIGN.md, "Milestone 4", part 4): 1. the
  analyses before codegen (done, three commits); 2. ABI and the module
  writer (done); 3. the stackifier; 4. lowering scalars, calls and
  control flow, with a run harness; 5. lowering memory and aggregates.
  `wasmparser` (validation, already a dev-dependency of `bluing-codegen`)
  and `wasmi` (running, for step 4) may be dev-dependencies only, agreed
  with the user; the compiler writes modules itself. Drop glue waits for
  `Drop` (milestone 6). Each step is one commit on `main` after the four
  checks; propose a split of a step into commits when it is big (as step
  1 was) and wait for the user.
- Effective visibilities are `bluing_hir::effective_vis` (resolution's
  part) and `bluing_ty::privacy` (rustc_privacy's `EmbargoVisitor`),
  keyed by `VisDef` (definitions, fields, constructors, impls, imports);
  `crates/bluing-typeck/tests/effective_vis` compares them with rustc's
  `#[rustc_effective_visibility]` (`rustc-effective-vis.py`). The
  reachable set and `Reachability` (`is_reachable_non_generic`,
  `encodes_mir`) are `bluing-mir/src/mono/`; the driver computes them
  after evaluation, before the promoted-constant lint.
- The collector is `bluing-mir/src/mono/collector/` (roots, the MIR
  visitor), with instances and their resolution (`mono/instance.rs`,
  `Solver::resolve_fn`), clone shims (`mono/shim.rs`), mentioned items and
  `mono_reachable` (`mono/mentioned.rs`), and rustc-style names
  (`mono/print.rs`). The driver runs it after the known-panics lint on
  bodies and before the lint on promoted constants. `tests/mono` compares
  with `-Zprint-mono-items=yes` (`rustc-mono.py`, the script's items
  only). `Queries::build_other_crates` lets it build `std`'s bodies;
  `Evaluator::runtime_mir` is each body's runtime MIR, once.
- Types have `TypeFlags` (`Interner::flags`); a folder or visitor that
  walks types should skip those without the flags it acts on, or a type
  that doubles at each instantiation makes it exponential.
- Types too big for wasm32 are `mono/layouts.rs`, run by the driver after
  collection found no errors (rustc's code generation laying out ABIs,
  locals and places; fatal, the first only).
- `bluing-codegen`: `abi.rs` (rustc's `FnAbi`, tested against
  `#[rustc_abi(debug)]`, and Bluing's wasm signatures: pairs as two
  values and two results, `u128` as two `i64`s, a return pointer first),
  `wasm/` (the encoder: `Module`, `Instr`, every MVP instruction plus
  multi-value, bulk memory, sign extension, saturating truncation),
  `memory.rs` (`MemoryLayout`: a 1 MiB stack first under
  `__stack_pointer`, then global allocations placed on demand with
  relocated pointers; table slot 0 empty, so function pointers are never
  null). Nothing assembles a script's module yet: function indices, the
  table and exports come with step 4; `tests/module.rs` assembles one by
  hand with `unreachable` bodies.

### Starting step 3 (the stackifier)

- DESIGN.md: "wasm's structured `block`/`loop`/`if` from MIR's
  control-flow graph, by Ramsey's 'Beyond Relooper' (the dominator tree in
  reverse postorder; `switchInt` as `br_table` or branches). MIR built
  from Rust is reducible, so an irreducible graph is a compiler bug."
  Ramsey's paper is "Beyond Relooper: recursive translation of
  unstructured control flow to structured control flow" (ICFP 2022); this
  is Bluing's own code, not a rustc port, so follow the paper.
- What exists: `Body::reverse_postorder` and `successors` in
  `bluing-mir/src/mir/cfg.rs`; no dominator tree yet (rustc's is
  `rustc_data_structures/src/graph/dominators/`, Lengauer-Tarjan; porting
  it is fine). Runtime MIR's terminators under `panic=abort`: `Goto`,
  `SwitchInt`, `Return`, `Unreachable`, `Call` (one target or none),
  `Assert`, `Drop` (no glue yet), no unwind edges in functions. A body
  may be lowered only in the blocks that run once monomorphized
  (`mono/mentioned.rs`'s `mono_reachable`).
- Keep the stackifier independent of instruction selection: it should
  produce a structured tree over MIR blocks (where each block's code goes,
  which `br` depth each edge is), which step 4 fills with instructions.
  Test it on hand-built graphs (loops, nested loops, `match` with many
  arms, early `return`, `break` out of nested loops) and on every function
  of the existing MIR test programs, checking each structured tree is
  valid (every edge a forward `br` to an enclosing `block` or a backward
  `br` to an enclosing `loop`) and, encoded with placeholder bodies,
  validates with `wasmparser`.
- The full test suite takes about 8 minutes (the fixture oracle about 5:
  every fixture runs the collector); run single test binaries while
  working (`cargo test -p bluing-codegen`, `--test mono`).

- Codegen starts from runtime MIR: what `transform/runtime_mir` gives
  after the known-panics lint (the driver, `crates/bluing/src/lib.rs`,
  builds it for a crate without errors). Under `panic=abort` it has no
  unwind edges in functions (`AbortUnwindingCalls`). Values live in wasm
  linear memory; layouts are `bluing-ty/src/layout/` (wasm32's, as
  `rustc_abi`). A panic (the `panic` intrinsic, a failed assertion)
  aborts with wasm's `unreachable`, as rustc's `panic=abort` does there;
  `std` has none of rustc's panic lang items for assertions.
- Lowering MIR to wasm is Bluing's own (rustc lowers through LLVM), so
  its correctness is checked by running, from step 4 on.

## How the compiler fits together

`bluing` (the driver, `crates/bluing/src/lib.rs`) runs the phases in order:

1. `bluing-syntax`: parse with rust-analyzer's parser, subset and attribute
   checks.
2. `bluing-hir`: module tree and item lowering (`lower/`), name resolution
   (`resolve/`), body lowering with local names resolved (`body/`).
3. `bluing-ty`: types, generics and every item's signature, impl checks.
4. `bluing-typeck`: well-formedness of items (`wf.rs`), then inference and
   checking of bodies (`pat/` for patterns, `traits/` for the trait
   solver). The driver checks each body through `Queries`, since
   evaluating a constant a type needs may check and build other bodies
   first (step 5's code, on demand).
5. `bluing-mir`: region scopes (`scope/`) and THIR (`thir/`) of each body
   whose type checking found no errors, then exhaustiveness and
   refutability on THIR (`thir/check_match.rs`, `pattern_analysis/`) for
   every body; MIR (`build/`, `mir/`) of each body without errors,
   validated and simplified (`Queries::mir_built`); for a crate without errors, the
   evaluator const checks (`check_consts/`) and promotes (`transform/`)
   every body and evaluates constants and statics (`interpret/`); then
   each body is lowered to runtime MIR (`transform/runtime_mir`), where the
   known-panics lint runs (`known_panics/`), all of it validated too.

6. After the known-panics lint, for a crate without errors: the reachable
   set (`bluing-mir/src/mono/reachable.rs`), the collector
   (`mono/collector/`), types too big for wasm32 (`mono/layouts.rs`),
   then the lint on promoted constants. `bluing-codegen` (ABI, memory,
   encoder) is not called by the driver yet.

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
- **Port from rustc's source, not from memory.** The MIR passes, the
  interpreter and the lints are ports of rustc's code at the nightly
  Bluing follows (commit `57d06900fd7d9ee06d3a7f323bb77f17ab3cfaf8`);
  fetch the file into the scratchpad with
  `curl -sfL https://raw.githubusercontent.com/rust-lang/rust/<commit>/<path>`
  and follow it function by function, keeping rustc's order of visits and
  side effects (they decide numbering, diagnostics and lint results).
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
