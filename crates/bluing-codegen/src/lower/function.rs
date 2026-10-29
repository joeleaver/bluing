//! One function: its locals, and its blocks' code in the stackifier's
//! structure.

use std::rc::Rc;

use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::{BasicBlock, Body, Place, Rvalue, StatementKind};
use bluing_mir::mono::instance::{self, Instance};
use bluing_ty::layout::{BackendRepr, Layout, Scalar};
use bluing_ty::ty::Substs;

use super::analyze::{LocalKind, layout_of, local_kinds};
use super::frame::Frame;
use super::place::PlaceRef;
use super::{Functions, Unsupported};
use crate::abi::{FnAbi, PassMode, ValType, fn_abi_of_instance, primitive_vals};
use crate::memory::MemoryLayout;
use crate::stackify::{Cfg, Item, stackify};
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::module::{Function, Module};

/// Where a MIR local's value is.
#[derive(Clone, Debug)]
pub(super) enum LocalRef {
    /// Of a zero-sized type: nowhere.
    Zst,
    /// Never defined or used.
    Unused,
    /// In wasm locals: for each of its layout's scalars (one, or two for a
    /// pair), the indices of the wasm locals holding its values.
    Operand {
        layout: Rc<Layout>,
        scalars: Vec<Vec<u32>>,
    },
    /// In its slot of the frame.
    Place(PlaceRef),
}

pub(super) struct FunctionCx<'a, 'e, 'cx> {
    pub ev: &'a mut Evaluator<'e, 'cx>,
    pub functions: &'a mut Functions,
    /// The global memory the code points into.
    pub memory: &'a mut MemoryLayout,
    /// The module the function is for: its types.
    pub module: &'a mut Module,
    pub body: &'a Body,
    /// The instance's generic arguments.
    pub substs: Substs,
    pub fn_abi: FnAbi,
    pub locals: Vec<LocalRef>,
    /// The frame, once a local or a call needs a slot.
    pub frame: Option<Frame>,
    /// Where in `code` each return is.
    pub returns: Vec<usize>,
    /// The number of wasm parameters, the first locals.
    params: u32,
    /// The types of the wasm locals after the parameters.
    wasm_locals: Vec<ValType>,
    pub code: Vec<Instr>,
}

/// The wasm function of `instance`, whose runtime MIR is `body`.
pub(super) fn lower(
    ev: &mut Evaluator<'_, '_>,
    functions: &mut Functions,
    memory: &mut MemoryLayout,
    module: &mut Module,
    instance: Instance,
    body: &Body,
) -> Result<Function, Unsupported> {
    let substs = instance.substs;
    let cfg = Cfg::of_body(ev, body, substs);
    let kinds = local_kinds(ev, body, substs, &cfg);
    let fn_abi = fn_abi_of_instance(ev, instance).expect("collected functions' ABIs lay out");
    let sig = fn_abi.wasm_sig();
    let mut fx = FunctionCx {
        ev,
        functions,
        memory,
        module,
        body,
        substs,
        fn_abi,
        locals: Vec::new(),
        frame: None,
        returns: Vec::new(),
        params: sig.params.len() as u32,
        wasm_locals: Vec::new(),
        code: Vec::new(),
    };
    fx.allocate_locals(&kinds);
    let structured = stackify(&cfg);
    let items = &structured.items;
    for (index, item) in items.iter().enumerate() {
        match item {
            Item::Block => fx.code.push(Instr::Block(BlockType::Empty)),
            Item::Loop => fx.code.push(Instr::Loop(BlockType::Empty)),
            Item::If => fx.code.push(Instr::If(BlockType::Empty)),
            Item::Else => fx.code.push(Instr::Else),
            Item::End => fx.code.push(Instr::End),
            &Item::Code(block) => fx.lower_block(block, items.get(index + 1))?,
            &Item::Br(depth) => fx.code.push(Instr::Br(depth)),
            // The code before it branched.
            Item::Table { .. } => {}
        }
    }
    // Code after a structure's `end` is reachable as far as validation
    // knows, though every path through it branched or left.
    if matches!(items.last(), Some(Item::End)) {
        fx.code.push(Instr::Unreachable);
    }
    fx.place_frame();
    Ok(Function {
        ty: fx.module.type_index(sig),
        locals: fx.wasm_locals,
        body: fx.code,
        name: bluing_mir::mono::print::instance(fx.ev.cx, instance),
    })
}

/// The scalars a layout's value is held as.
pub(super) fn scalars_of(layout: &Layout) -> Vec<Scalar> {
    match layout.backend_repr {
        BackendRepr::Scalar(a) => vec![a],
        BackendRepr::ScalarPair(a, b) => vec![a, b],
        BackendRepr::Memory { .. } => Vec::new(),
    }
}

impl FunctionCx<'_, '_, '_> {
    /// Each local's place: an argument's value in its parameters, every
    /// other operand in new wasm locals, a local that needs memory in the
    /// frame (an argument stored there from its parameters), except an
    /// argument passed by pointer, at that pointer, and the result passed
    /// by pointer, at the return pointer (rustc's `allocate_local` and
    /// `arg_local_refs`).
    fn allocate_locals(&mut self, kinds: &[LocalKind]) {
        let indirect_ret = self.fn_abi.ret.mode == PassMode::Indirect;
        // The return pointer is the first parameter.
        let mut next_param = u32::from(indirect_ret);
        for (index, (decl, &kind)) in self.body.local_decls.iter().zip(kinds).enumerate() {
            let layout = layout_of(self.ev, decl.ty, self.substs);
            let ty = instance::monomorphize(self.ev, decl.ty, self.substs);
            if index == 0 && indirect_ret {
                self.locals.push(LocalRef::Place(PlaceRef {
                    meta: None,
                    base: 0,
                    offset: 0,
                    ty,
                    align: layout.align,
                    layout,
                }));
                continue;
            }
            let is_arg = (1..=self.body.arg_count).contains(&index);
            // An argument's pass mode and parameters, whatever its kind.
            let mut params = Vec::new();
            let mut mode = None;
            if is_arg {
                let arg = &self.fn_abi.args[index - 1];
                mode = Some(arg.mode);
                let count = arg.vals().len() as u32;
                params = (next_param..next_param + count).collect();
                next_param += count;
            }
            let local = match kind {
                LocalKind::Zst => LocalRef::Zst,
                LocalKind::Unused => LocalRef::Unused,
                LocalKind::Memory if mode == Some(PassMode::Indirect) => {
                    LocalRef::Place(PlaceRef {
                        meta: None,
                        base: params[0],
                        offset: 0,
                        ty,
                        align: layout.align,
                        layout,
                    })
                }
                LocalKind::Memory => {
                    let place = self.slot(ty, layout);
                    match mode {
                        None => {}
                        Some(PassMode::Direct { .. } | PassMode::Pair) => {
                            for &param in &params {
                                self.code.push(Instr::LocalGet(param));
                            }
                            self.store(&place);
                        }
                        Some(PassMode::Cast { size }) => {
                            self.code.push(Instr::LocalGet(params[0]));
                            self.store_cast(&place, size);
                        }
                        // Zero-sized, or at its pointer (above).
                        Some(PassMode::Ignore | PassMode::Indirect) => {
                            unreachable!("an argument in memory has data and a copy here")
                        }
                    }
                    LocalRef::Place(place)
                }
                LocalKind::Operand => {
                    let mut params = params.into_iter();
                    let mut scalars = Vec::new();
                    for scalar in scalars_of(&layout) {
                        let vals = primitive_vals(scalar.primitive());
                        let indices = if is_arg {
                            (params.by_ref()).take(vals.len()).collect()
                        } else {
                            vals.into_iter().map(|ty| self.new_local(ty)).collect()
                        };
                        scalars.push(indices);
                    }
                    LocalRef::Operand { layout, scalars }
                }
            };
            self.locals.push(local);
        }
        assert_eq!(
            next_param, self.params,
            "the arguments take every parameter"
        );
    }

    /// A new wasm local of type `ty`.
    pub fn new_local(&mut self, ty: ValType) -> u32 {
        self.wasm_locals.push(ty);
        self.params + self.wasm_locals.len() as u32 - 1
    }

    /// `block`'s statements and terminator; `next` is the item after its
    /// code, which says how a switch branches.
    fn lower_block(&mut self, block: BasicBlock, next: Option<&Item>) -> Result<(), Unsupported> {
        let data = self.body.block(block);
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(place, rvalue) => self.lower_assign(place, rvalue)?,
                StatementKind::FakeRead(..)
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::Nop => {}
            }
        }
        self.lower_terminator(block, next)
    }

    /// `place = rvalue`.
    fn lower_assign(&mut self, place: &Place, rvalue: &Rvalue) -> Result<(), Unsupported> {
        if let Some(dst) = self.memory_place(place)? {
            if !dst.layout.is_zst() {
                self.store_rvalue(&dst, rvalue)?;
            }
            return Ok(());
        }
        // An operand local (the analysis gave any local written through a
        // projection a place).
        let local = place
            .as_local()
            .expect("an operand local is assigned whole");
        match self.locals[local.index()].clone() {
            LocalRef::Zst => {}
            LocalRef::Operand { layout, scalars } => {
                match rvalue {
                    Rvalue::Aggregate(kind, operands) => {
                        let ty = self.body.local(local).ty;
                        let ty = instance::monomorphize(self.ev, ty, self.substs);
                        self.push_aggregate(kind, operands, ty, &layout)?;
                    }
                    _ => self.push_rvalue(rvalue)?,
                }
                self.set_scalars(&scalars);
            }
            LocalRef::Unused => unreachable!("an assigned local is defined"),
            LocalRef::Place(_) => unreachable!("a place in memory is found above"),
        }
        Ok(())
    }

    /// Pops a value into the wasm locals of `scalars`.
    pub fn set_scalars(&mut self, scalars: &[Vec<u32>]) {
        for &index in scalars.iter().flatten().rev() {
            self.code.push(Instr::LocalSet(index));
        }
    }

    /// Pushes the value of `rvalue`.
    pub(super) fn push_rvalue(&mut self, rvalue: &Rvalue) -> Result<(), Unsupported> {
        match rvalue {
            Rvalue::Use(operand, _) => self.push_operand(operand),
            Rvalue::BinaryOp(op, operands) => self.push_binary(*op, &operands.0, &operands.1),
            Rvalue::UnaryOp(op, operand) => self.push_unary(*op, operand),
            Rvalue::Cast(kind, operand, ty) => self.push_cast(*kind, operand, *ty),
            Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => self.push_reference(place),
            // Built where they go (`aggregate.rs`); `[x; N]` of a value
            // is in memory.
            Rvalue::Repeat(..) | Rvalue::Aggregate(..) => {
                unreachable!("an aggregate is built into its place or local")
            }
            Rvalue::Discriminant(place) => self.push_discriminant(place),
            Rvalue::CopyForDeref(place) => {
                self.push_operand(&bluing_mir::mir::Operand::Copy(place.clone()))
            }
        }
    }
}
