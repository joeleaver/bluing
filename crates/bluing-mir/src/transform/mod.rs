//! The passes on MIR after building, as rustc runs them: up to borrow
//! checking (`mir_built` and `mir_promoted`), the control-flow graph is
//! simplified once built, then (once the body is const checked) the
//! constants it requires are found, its promotable borrows are promoted,
//! and the graph is simplified again; after borrow checking, the body is
//! lowered to runtime MIR (`runtime`), drops elaborated (`elaborate`).

mod elaborate;
mod patch;
mod promote;
mod required_consts;
mod runtime;
mod simplify;

use std::rc::Rc;

use bluing_typeck::BodyEnv;

pub use required_consts::is_required;
pub use runtime::{runtime_mir, shim_passes};
pub use simplify::simplify_cfg;

use crate::interpret::Evaluator;
use crate::mir::Body;

/// A body after promotion, with the constants promoted out of it.
#[derive(Debug)]
pub struct PromotedMir {
    pub body: Rc<Body>,
    pub promoted: Vec<Rc<Body>>,
}

/// Promotes `body` (built and simplified, its constant context const
/// checked), as rustc's `mir_promoted`: promotion may evaluate constants
/// (an index or divisor), which `ev` does.
pub fn mir_promoted(ev: &mut Evaluator<'_, '_>, mut body: Body) -> PromotedMir {
    required_consts::compute_required_consts(&mut body);
    let mut env = BodyEnv::new(ev.cx, body.owner.body());
    let (mut temps, candidates) = promote::collect_temps_and_candidates(&body);
    let candidates = promote::validate_candidates(ev, &mut env, &body, &mut temps, candidates);
    let substs = env.identity_substs(ev.cx);
    let promoted = promote::promote_candidates(ev.cx, &mut body, temps, candidates, substs);
    simplify_cfg(&mut body);
    PromotedMir {
        body: Rc::new(body),
        promoted: promoted.into_iter().map(Rc::new).collect(),
    }
}
