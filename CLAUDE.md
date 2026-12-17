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
- **Port from rustc, keep its shape.** MIR (`bluing-mir/src/mir/`) is built
  from THIR as `rustc_mir_build` builds it; borrow checking must agree with
  NLL, which depends on MIR's exact shape. Type checking keeps rustc's region
  variables (`Region::Infer`). Where MIR needs something type checking did
  not record, record it in `TypeckResults`, don't recompute it.
- Lowering MIR to wasm is Bluing's own, so its correctness is checked by
  running (`tests/run.rs`, against rustc's `wasm32-wasip1` output).
- **Dependencies and steps.** The compiler writes wasm modules itself;
  `wasmparser` and `wasmi` are dev-dependencies only, agreed with the user.
  Each milestone step is one commit after the four checks; propose a split
  into commits when a step is big, and wait for the user.
- **Landing.** Work mostly goes straight to `main` with no PR (see "Checks");
  the global rule for PRs and `develop` applies once the project has users.
- **Compare MIR with rustc's:** `crates/bluing-mir/tests/mir/rustc-mir.py`
  (details in `docs/internals.md`, "MIR").

## Where things stand

As of 2026-10-29, milestones 1 to 4 are done (wasm codegen, `blu build`, `blu run`).
Milestone 5, borrow checking, is under way: part 1 (moves, initialization,
mutability) is done; part 2 (regions) is in progress. The roadmap in
DESIGN.md is current; the running narrative is in `docs/status.md`.

## Read before you touch

- `DESIGN.md`: scope, decisions, roadmap, testing. First, always.
- `docs/status.md`: what each milestone part landed and where its code is.
- `docs/internals.md`: the phase pipeline and notes per area (MIR building
  and passes, constants in types and exhaustiveness, collector and
  reachability, ABI and memory, the stackifier, lowering and builtins, test
  harnesses). Read the area's section before changing it.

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

Run all of these on the final head before pushing:

```bash
cargo fmt --all --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo build -p bluing --target wasm32-unknown-unknown --locked
for f in examples/*.blu; do cargo run -q -p bluing-cli -- check "$f" && rustc --edition 2024 --crate-type bin -o /tmp/example "$f"; done
```

- **Per PR and per landing:** CI (`.github/workflows/ci.yml`, on pull requests
  and every push to `main`, under a minute for the first four plus the
  example check) runs the same list: `cargo fmt`, clippy, `cargo test`, the
  wasm build, and each `examples/*.blu` through `bluing-cli check`. There is
  no batching and there are no release-only checks.
- The full local suite takes about 8 minutes (the fixture oracle about 5).
  While working run single binaries: `cargo test -p bluing-codegen`,
  `--test mono`.
- CI uses the latest stable Rust, so a new stable release can turn an oracle
  test red with no change of ours.
