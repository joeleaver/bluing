//! WebAssembly code generation: function ABIs, the layout of linear
//! memory, structured control flow, lowering MIR bodies, and the module
//! encoder. See "Milestone 4, part 4" in DESIGN.md.

pub mod abi;
pub mod lower;
pub mod memory;
pub mod stackify;
pub mod wasm;
