# Where things stand (implementation status)

Moved out of CLAUDE.md (2026-12-17) to keep it small. The roadmap in DESIGN.md is canonical; this is the running narrative of what each milestone part landed and where its code lives. Update it when a part lands.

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

