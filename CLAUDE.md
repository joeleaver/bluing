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

The roadmap in DESIGN.md marks what is done. As of 2026-10-26: milestones 1
to 3 and part 1 of milestone 4 (THIR and region scopes, in `bluing-mir`)
are done; **next is part 2, MIR building** ("Milestone 4" in DESIGN.md).
Until constant evaluation (part 3) Bluing accepts programs rustc rejects
only through constant evaluation; DESIGN.md lists them. The trait solver
is `crates/bluing-typeck/src/traits/`; operators are `ops.rs` and
`ops_overloaded.rs` there, coercions `coerce/`, casts `cast.rs`, const
checking `const_check.rs`. Derives generate impl source in
`crates/bluing-hir/src/lower/derive/`. `std`'s generated impls come from
`crates/bluing-std/build/generate.rs`.

### Starting MIR building (milestone 4, part 2)

- Build MIR from THIR (`bluing_mir::thir::build_thir`), following rustc's
  `rustc_mir_build` (`as_place`, `as_operand`, `as_rvalue`, `into`,
  `matches/`), not a design of our own: borrow checking (milestone 5) must
  agree with NLL, which depends on MIR's exact shape (temporaries and
  their `StorageLive`/`StorageDead`, fake reads and borrows in `match`,
  two-phase borrows, `FalseEdge`/`FalseUnwind`).
- Decided already (DESIGN.md, "Milestone 4"): no unwinding or cleanup
  blocks (panics abort); overflow, division and bounds checks as `Assert`
  terminators; drops only of values whose type may need them (so far only
  generic ones, as `std` has no `Drop` yet). Add a MIR validator (types
  of every assignment and call) and a printer for tests, as THIR has.
- THIR is only built for bodies without errors; the driver should build
  MIR only when checking reported none.
- Where MIR needs something type checking did not record, record it in
  `TypeckResults` as rustc's typeck results do (that is how deref targets,
  two-phase borrows and struct update field types got there), rather than
  recomputing it.
- Printing THIR for small programs and comparing with what rustc would
  produce found four places where Bluing's type checking differed from
  rustc's in shape; do the same with MIR.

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
5. `bluing-mir`: region scopes (`scope/`) and THIR (`thir/`) of each body
   (only its tests build them until MIR building, which comes next, joins
   the driver).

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
