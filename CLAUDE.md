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

The roadmap in DESIGN.md marks what is done. As of 2026-10-29: milestones 1
to 4 are done. Milestone 4's parts: THIR, region scopes and
MIR building (`bluing-mir`); lint levels and MIR source scopes; layout;
the interpreter (`bluing-mir/src/interpret/`); promotion
(`transform/`); runtime MIR with drop elaboration (`transform/runtime/`,
`transform/elaborate/`); the known-panics lint (`known_panics/`); and
step 7, constants evaluated where types, discriminants and patterns need
them. Part 4, wasm codegen, is split into five steps in DESIGN.md; step 1
(effective visibilities, the reachable set, the collector, types too big
for wasm32), step 2 (the ABI, the encoder, linear memory, in
`bluing-codegen`), step 3 (the stackifier) and step 4 (lowering
scalars, calls and control flow: module assembly and the run harness,
integer operators, floats, 128-bit integers and float `%`, function
pointers) and step 5 (lowering memory and aggregates, six commits:
the frame and places, arguments by pointer and copies, aggregates and
enums, global memory, arrays and slices, and the driver) are done: part 4
is complete. `bluing::check` generates the module of a crate without
errors (`Checked::module`) and `blu build` writes it. **Part 5, running
scripts, is next** (DESIGN.md, "Milestone 4", part 5, split into three
commits on 2026-10-29): a script is a WASI preview 1 command, rustc's
`wasm32-wasip1` output is the oracle for runs, and `bluing-wasi` hosts
modules on wasmi. Commits 5.1 (host imports, `bluing-wasi`,
`std::process::{exit, abort}`), 5.2 (binary crates: `CrateType`,
`main` found in `bluing-hir/src/resolve/entry.rs` and checked in
`bluing-typeck/src/entry.rs`, `std::rt::lang_start`, `_start` in
`bluing-codegen/src/lower/entry.rs`, `crates/bluing/tests/scripts.rs`
running executables against rustc's `wasm32-wasip1` ones) and 5.3
(`blu run`, `bluing-cli/src/run.rs`) are done: **milestone 4 is
complete. Milestone 5, borrow checking, is under way** (DESIGN.md,
"Milestone 5: borrow checking", split into four parts on 2026-10-29:
1. moves, initialization and mutability, four commits; 2. regions; 3.
borrows; 4. drops in constant contexts). Commit 1.1, the dataflow
framework (`bluing-mir/src/dataflow/`, rustc's `rustc_mir_dataflow`:
`Analysis`, `iterate_to_fixpoint`, `ResultsCursor`, `visit_results`,
`MoveData` for any filter, the three initialization analyses), is done;
drop elaboration and the const qualif resolver run on it. Commit 1.2,
moves and initialization (`bluing-mir/src/borrowck/`, rustc's
`MirBorrowckCtxt` without borrows: E0382 `moved`, E0381
`uninitialized`; `Evaluator::mir_borrowck` taints bodies; call
arguments are `Spanned<Operand>`), and 1.3, move errors
(`borrowck/move_errors.rs`, E0507/E0508 `move-out`, grouped by the
`opt_match_place` MIR records in `LocalInfo::User`'s `BindingForm`), and
1.4, mutability (`borrowck/mutability.rs`, E0384/E0594/E0596
`mutability`; `borrowck/used_muts.rs`, the `unused_mut` lint), are done:
**part 1 is complete. Part 2, regions, is under way**, split on
2026-10-29 into eight commits (DESIGN.md: 2.1 lifetime parameters as
rustc's, 2.2 higher-ranked function pointers, 2.3 user type annotations
in MIR, 2.4 universal regions and renumbering, 2.5 the MIR type
checker, 2.6 liveness, 2.7 region inference, 2.8 region errors). 2.1 is
done: late-bound lifetimes (`Hir::late_bound`, from
`bluing-hir/src/resolve/bound_vars.rs`) leave `generics_of` and are bound
by the signature (`Region::Bound`, `bluing-ty/src/binder.rs`; free in
the body as `Region::LateParam`), impl headers' elided lifetimes are the
impl's parameters. 2.2 is done: function items reify with their
late-bound lifetimes bound, fn-pointer coercions run rustc's leak check
(`bluing-typeck/src/leak_check.rs`, `Region::Placeholder`,
`bluing_base::scc`), runtime MIR has `Subtyper`'s `Subtype` casts
(`transform/runtime/subtyper.rs`) and bodies a `MirPhase`; 2.3 is
next. What is not supported yet is listed in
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
  writer (done); 3. the stackifier (done); 4. lowering scalars, calls and
  control flow, with a run harness (done, seven commits); 5. memory
  and aggregates (six commits: 5.1 frame and places, done; 5.2
  arguments and results by pointer or cast, and copies, done; 5.3
  aggregates, done in two commits (5.3.1 structs, tuples and arrays;
  5.3.2 enums); 5.4 global memory and 5.5 arrays, slices and `&str`,
  done; 5.4 global memory; 5.5 arrays, slices and `&str`; 5.6
  the driver);
  5. lowering memory and aggregates, with the frame.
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
  only). Constructors called as functions get rustc's `build_adt_ctor`
  MIR (`mono/shim.rs`, `MonoItems::ctors`); MIR's owner is a
  `MirOwner` (a HIR body owner or a constructor; `MirOwner::env` gives
  its typing environment). `Queries::build_other_crates` lets it build `std`'s bodies;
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

### The stackifier (step 3)

- `bluing-codegen/src/stackify/` is Ramsey's "Beyond Relooper" (Bluing's
  own code, following the paper). `Cfg::of_body(ev, body, substs)` is
  the graph of an instance's runtime MIR: the blocks `mono_reachable`
  keeps, a `switchInt` on a constant (`mono::const_switch`) as a jump,
  no unwinding edges. `stackify` gives `Structured`, a flat sequence of
  `Item`s as wasm writes them: `Code(bb)` is a block's statements and
  terminator up to where it goes, followed by `Br(depth)`, `If` (a
  switch with one value: the then arm is that value's target) or
  `Table` (depths per value and otherwise), or by the target's code;
  nothing follows a block that leaves.
- Dominators are rustc's, ported: `bluing_mir::graph` (the
  `ControlFlowGraph` trait) and `graph/dominators.rs`.
- `tests/stackify.rs` checks every structured result runs as its graph
  (`support/structured.rs`'s `check`) and validates.

### Lowering (step 4)

- `bluing-codegen/src/lower/`: `mod.rs` (the module, `Functions` with
  the imports first,
  exports), `analyze.rs` (which locals are wasm locals:
  rustc's `analyze.rs` without the SSA rule, see DESIGN.md),
  `function.rs` (locals, the walk over the stackifier's items,
  statements, `push_rvalue`), `operand.rs` (operands, fields of
  operands, constants through `Evaluator::eval_mir_constant`),
  `terminator.rs` (switches, assertions, returns), `call.rs` (calls
  by the callee's ABI: `lower_call_with`, the return destination,
  arguments by pointer or cast), `fn_ptr.rs`
  (function pointers: table slots from `Functions::table_slot`,
  `call_indirect` by `abi::fn_abi_of_fn_ptr`), `frame.rs` (the frame
  on the shadow stack: `slot` as locals and calls need one,
  `push_return`, and `place_frame` writing the prologue and the
  epilogues once the body is lowered), `place.rs` (`PlaceRef`,
  `memory_place` (None for operand locals), `load`, `store`, `copy`,
  `load_cast`/`store_cast`, `push_address`), `aggregate.rs`
  (`store_rvalue` into a place: aggregates field by field, `[x; N]`;
  `push_aggregate` as values), `enums.rs` (tags: `tag_value`,
  `set_discr`, `push_discriminant` with rustc's niche decodings),
  `pointer.rs` (pointer casts, unsizing, metadata, wide pointer
  comparisons), `index.rs` (elements and subslices). A `PlaceRef` of an
  unsized place has its metadata (`meta`, a slice's length). A downcast
  place has the
  variant's layout (`Layout::for_variant`). To see which layout rustc
  gives a type, use `#[rustc_dump_layout(debug)]` (renamed from
  `rustc_layout`) with the pinned nightly. `LocalRef::Place` is a local in the frame, or
  at the pointer an argument or the result is passed by.
  `FunctionCx` holds the `Module` for type indices and the
  `MemoryLayout` of global memory (constants in memory, statics,
  promoted references, placed as code points into them); `new_module`
  starts a module (memory, `__stack_pointer`) and `write_memory` writes
  the data, relocated, before `Functions::finish`. Narrow
  integers are kept extended to 32 bits in their `i32`.
- `rvalue.rs` has the integer operators and casts (`Int`, `int_of`,
  `extend_narrow`) and sends floats to `float.rs` and 128-bit integers
  (`Int::size == 16`) to `wide.rs`. Float `%` calls libm's `fmod`
  (`builtins/fmod.rs`), whose `f64` reduction calls the 128-bit
  division and multiplication ports, as on wasm32.
- `builtins/` holds the compiler's own functions: ports of the
  `compiler-builtins`/`libm` routines rustc's wasm32 code calls (find
  which with `rustc --emit=obj` and `wasm-tools print`, looking at the
  imports), one file per source file, written with `asm.rs`'s `Asm`
  (128-bit `Pair`s of locals: `add`, `sub`, `lt_u`, `leading_zeros`,
  and `lshr`/`shl`/`mul` calling the shift and `__multi3` ports, as the
  compiled source does; `ints.rs` gives `fmod`'s `U` and `D` at either
  width). A builtin may call others (`__divti3` calls
  `__udivti3`, which calls `u128_div_rem`).
  `Functions::builtin` gives one's index (after the instances) and
  `Functions::finish` writes those called. A port follows the source at
  the pinned commit case by case.
- Mutate a
  port (break one branch) to check the fixture reaches it: the first
  division fixture missed the trifecta's correction branch, and the
  first conversion fixture the sticky bits. A Python model of a port
  finds the inputs that reach a branch. A run that
  exhausts its fuel fails the harness. Generic
  helpers in run fixtures that compare through `PartialOrd`/`PartialEq`
  take references, so they wait for step 5: write comparisons out.
- `tests/run.rs` is the harness: `// run: f(args)` lines in
  `tests/run/*.blu`, run on Bluing's module and rustc's (`rustc` on the
  path, `--target wasm32-wasip1`) under `wasmi` with `bluing-wasi`'s
  WASI functions (a run may also end by `std::process::exit`) (`portable-dispatch`: its tail-call dispatch grows
  the native stack in unoptimized builds). Only scalars cross the
  boundary, but a 128-bit or tuple result is given part by part by
  wrappers added to both modules; floats compare by bits, all NaNs
  alike. Until indexing (5.5), fixtures read arrays through pointers
  (a type read out of a raw pointer must be `Copy`: rustc rejects
  moving out of one, E0507, as Bluing does). Every behavior a commit lowers gets run cases, traps
  included (a failing assertion traps in both).
- `tests/lower.rs` checks exports, builtins and the table, and that
  every function collected from `bluing-mir`'s test programs lowers to
  valid wasm. Lowering cannot fail: drop glue (milestone 6) and
  intrinsics besides `panic` are assertions, neither reachable yet.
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
   then the lint on promoted constants; then, still without errors,
   `bluing-codegen` (ABI, memory, stackifier, lowering, encoder)
   generates the module (`Checked::module`, which `blu build` writes).
   Every test check asserts a module exactly without errors, and valid.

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
