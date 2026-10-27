//! THIR, MIR and building MIR from type-checked bodies, as rustc builds
//! them: region scopes from the body's HIR, then THIR (a tree in which
//! everything type checking decided is explicit), then MIR. See "Milestone
//! 4" in DESIGN.md.

mod build;
pub mod check_consts;
pub mod interpret;
pub mod known_panics;
pub mod mir;
pub mod scope;
pub mod thir;
pub mod transform;

pub use build::build_mir;
