//! THIR, MIR and building MIR from type-checked bodies, as rustc builds
//! them: region scopes from the body's HIR, then THIR (a tree in which
//! everything type checking decided is explicit), then MIR. Each body is
//! type checked and built when first needed ([`Queries`]), as constant
//! evaluation may need it during type checking. See "Milestone 4" in
//! DESIGN.md.

pub mod borrowck;
mod build;
pub mod check_consts;
pub mod dataflow;
pub mod graph;
pub mod interpret;
pub mod known_panics;
pub mod mir;
pub mod mono;
mod pattern_analysis;
mod queries;
pub mod scope;
pub mod thir;
pub mod transform;

pub use build::build_mir;
pub use queries::{NoMir, Queries};
