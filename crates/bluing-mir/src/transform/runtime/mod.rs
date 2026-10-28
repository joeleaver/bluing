//! Runtime MIR: what rustc's passes after borrow checking make of a body
//! (`run_analysis_cleanup_passes`, then `run_runtime_lowering_passes`, up
//! to its known-panics lint), which the lint and code generation see.
//! rustc's passes here that cannot change Bluing's MIR do not run:
//! `ImpossiblePredicates` (a body whose where clauses cannot hold, which
//! stable Rust rejects), `RemoveNoopLandingPads` (only when panics
//! unwind), `PostAnalysisNormalize` (types are as normal already, there
//! being no opaque types), `AddMovesForPackedDrops` (no `repr(packed)`),
//! `ElaborateBoxDerefs` and `StateTransform` (no `Box`, no coroutines);
//! `Subtyper`'s casts need higher-ranked function pointer types, which
//! Bluing's types do not have yet (see DESIGN.md).

mod cleanup;
mod derefer;

use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::BodyEnv;

use super::elaborate::elaborate_drops;
use super::simplify::simplify_cfg;
use crate::mir::Body;

/// Lowers `body`, after promotion, to runtime MIR.
pub fn runtime_mir(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    env: &mut BodyEnv,
    body: &mut Body,
) {
    cleanup::cleanup_post_borrowck(body);
    simplify_cfg(body);
    derefer::derefer(body, &mut cx.interner);
    cleanup::critical_call_edges(body);
    elaborate_drops(cx, consts, env, body);
    cleanup::abort_unwinding_calls(body);
    derefer::erase_deref_temps(body);
}

/// The passes rustc runs on the MIR of a shim it builds (`make_shim`):
/// places dereferencing a pointer in the middle split, the graph
/// simplified, unwinding aborted, critical call edges split. A shim's MIR
/// is runtime MIR from the start.
pub fn shim_passes(body: &mut Body, interner: &mut bluing_ty::ty::Interner) {
    derefer::derefer(body, interner);
    simplify_cfg(body);
    cleanup::abort_unwinding_calls(body);
    cleanup::critical_call_edges(body);
    derefer::erase_deref_temps(body);
}
