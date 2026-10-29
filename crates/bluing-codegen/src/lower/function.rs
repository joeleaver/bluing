//! One function: its locals, and its blocks' code in the stackifier's
//! structure.

use std::rc::Rc;

use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::{BasicBlock, Body, Rvalue, StatementKind};
use bluing_mir::mono::instance::Instance;
use bluing_ty::layout::{BackendRepr, Layout, Scalar};
use bluing_ty::ty::Substs;

use super::analyze::{LocalKind, layout_of, local_kinds};
use super::{Functions, Unsupported};
use crate::abi::{FnAbi, PassMode, ValType, fn_abi_of_instance, primitive_vals};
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
}

pub(super) struct FunctionCx<'a, 'e, 'cx> {
    pub ev: &'a mut Evaluator<'e, 'cx>,
    pub functions: &'a mut Functions,
    /// The module the function is for: its types.
    pub module: &'a mut Module,
    pub body: &'a Body,
    /// The instance's generic arguments.
    pub substs: Substs,
    pub fn_abi: FnAbi,
    pub locals: Vec<LocalRef>,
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
    module: &mut Module,
    instance: Instance,
    body: &Body,
) -> Result<Function, Unsupported> {
    let substs = instance.substs;
    let cfg = Cfg::of_body(ev, body, substs);
    let kinds = local_kinds(ev, body, substs, &cfg);
    let fn_abi = fn_abi_of_instance(ev, instance).expect("collected functions' ABIs lay out");
    if fn_abi.ret.mode == PassMode::Indirect {
        return Err(Unsupported::new("results passed by pointer"));
    }
    let sig = fn_abi.wasm_sig();
    let mut fx = FunctionCx {
        ev,
        functions,
        module,
        body,
        substs,
        fn_abi,
        locals: Vec::new(),
        params: sig.params.len() as u32,
        wasm_locals: Vec::new(),
        code: Vec::new(),
    };
    fx.allocate_locals(&kinds)?;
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
    /// other operand in new wasm locals.
    fn allocate_locals(&mut self, kinds: &[LocalKind]) -> Result<(), Unsupported> {
        let mut next_param = 0;
        for (index, (decl, &kind)) in self.body.local_decls.iter().zip(kinds).enumerate() {
            let layout = layout_of(self.ev, decl.ty, self.substs);
            let local = match kind {
                LocalKind::Zst => LocalRef::Zst,
                LocalKind::Unused => LocalRef::Unused,
                LocalKind::Memory => {
                    return Err(Unsupported::new("locals that need a place in memory"));
                }
                LocalKind::Operand => {
                    let is_arg = (1..=self.body.arg_count).contains(&index);
                    let mut scalars = Vec::new();
                    for scalar in scalars_of(&layout) {
                        let vals = primitive_vals(scalar.primitive());
                        let indices = if is_arg {
                            let start = next_param;
                            next_param += vals.len() as u32;
                            (start..next_param).collect()
                        } else {
                            vals.into_iter().map(|ty| self.new_local(ty)).collect()
                        };
                        scalars.push(indices);
                    }
                    if is_arg {
                        let mode = self.fn_abi.args[index - 1].mode;
                        if !matches!(mode, PassMode::Direct { .. } | PassMode::Pair) {
                            return Err(Unsupported::new("arguments passed by pointer or cast"));
                        }
                    }
                    LocalRef::Operand { layout, scalars }
                }
            };
            // An argument that is not an operand still takes its
            // parameters.
            if (1..=self.body.arg_count).contains(&index)
                && !matches!(local, LocalRef::Operand { .. })
            {
                next_param += self.fn_abi.args[index - 1].vals().len() as u32;
            }
            self.locals.push(local);
        }
        assert_eq!(
            next_param, self.params,
            "the arguments take every parameter"
        );
        Ok(())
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
                StatementKind::Assign(place, rvalue) => {
                    let Some(local) = place.as_local() else {
                        return Err(Unsupported::new("assigning to a projection"));
                    };
                    match self.locals[local.index()].clone() {
                        LocalRef::Zst => {}
                        LocalRef::Operand { scalars, .. } => {
                            self.push_rvalue(rvalue)?;
                            self.set_scalars(&scalars);
                        }
                        LocalRef::Unused => unreachable!("an assigned local is defined"),
                    }
                }
                StatementKind::FakeRead(..)
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::Nop => {}
            }
        }
        self.lower_terminator(block, next)
    }

    /// Pops a value into the wasm locals of `scalars`.
    pub fn set_scalars(&mut self, scalars: &[Vec<u32>]) {
        for &index in scalars.iter().flatten().rev() {
            self.code.push(Instr::LocalSet(index));
        }
    }

    /// Pushes the value of `rvalue`.
    fn push_rvalue(&mut self, rvalue: &Rvalue) -> Result<(), Unsupported> {
        match rvalue {
            Rvalue::Use(operand, _) => self.push_operand(operand),
            Rvalue::BinaryOp(op, operands) => self.push_binary(*op, &operands.0, &operands.1),
            Rvalue::UnaryOp(op, operand) => self.push_unary(*op, operand),
            Rvalue::Cast(kind, operand, ty) => self.push_cast(*kind, operand, *ty),
            Rvalue::Ref(..) | Rvalue::RawPtr(..) => Err(Unsupported::new("references")),
            Rvalue::Repeat(..) | Rvalue::Aggregate(..) => Err(Unsupported::new("aggregates")),
            Rvalue::Discriminant(_) => Err(Unsupported::new("reading discriminants")),
            Rvalue::CopyForDeref(_) => Err(Unsupported::new("dereferences")),
        }
    }
}
