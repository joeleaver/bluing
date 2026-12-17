//! Dataflow on MIR, as rustc's `rustc_mir_dataflow`: the framework
//! (`framework`, with its domains in `lattice`), move paths
//! (`move_paths`), what each point does to their initialization
//! (`drop_flag_effects`) and the initialization analyses (`impls`) that
//! drop elaboration and borrow checking use.

pub mod drop_flag_effects;
pub mod framework;
pub mod impls;
pub mod lattice;
pub mod move_paths;

pub use framework::{
    Analysis, Results, ResultsCursor, ResultsVisitor, SwitchTargetIndex, TerminatorEdges, edges,
    visit_results,
};
pub use lattice::{DenseBitSet, GenKill, Idx, JoinSemiLattice, MaybeReachable};
