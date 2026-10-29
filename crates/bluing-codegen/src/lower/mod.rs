//! Lowering MIR to wasm: a script's module from the items the collector
//! found. Each function instance is a wasm function, in the order they
//! were collected, with its runtime MIR lowered: its control flow as the
//! stackifier structures it, its locals as wasm locals where they can be
//! (`analyze.rs`), its statements and terminators as instructions.
//!
//! Lowering cannot fail: what code generation does not handle yet cannot
//! reach it (drop glue: no type needs dropping before `std` has `Drop`,
//! milestone 6).

mod aggregate;
mod analyze;
mod builtins;
mod call;
mod entry;
mod enums;
mod float;
mod fn_ptr;
mod frame;
mod function;
mod index;
mod operand;
mod place;
mod pointer;
mod rvalue;
mod terminator;
mod wide;

use std::collections::BTreeMap;
use std::rc::Rc;

use bluing_hir::body::BodyOwner;
use bluing_hir::effective_vis::VisDef;
use bluing_hir::{CrateId, DefId};
use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::Body;
use bluing_mir::mono::Reachability;
use bluing_mir::mono::collector::{Entry, MonoItem, MonoItems};
use bluing_mir::mono::instance::{Instance, InstanceDef};
use bluing_ty::ty::CallableId;

use crate::abi::ValType;
use crate::memory::{MemoryLayout, STACK_SIZE};
use crate::wasm::instr::Instr;
use crate::wasm::module::{Export, ExportKind, Function, Global, Import, Module};

pub use analyze::{LocalKind, local_kinds};
pub use builtins::Builtin;
pub use entry::START;

/// The functions of the module: the imports (the functions the host
/// provides that code uses, as collection found them) first, as wasm
/// numbers them; then each collected instance's index, in the order
/// collection found them; then the builtins code calls, in the order
/// first called. Intrinsics have none: they are lowered where they are
/// called. The functions made function pointers have slots in the table,
/// from 1 in the order first made one: a function pointer is its slot.
pub struct Functions {
    pub imports: Vec<Instance>,
    pub instances: Vec<Instance>,
    indices: BTreeMap<Instance, u32>,
    builtins: Vec<Builtin>,
    table: Vec<Instance>,
}

impl Functions {
    pub fn of(mono: &MonoItems) -> Functions {
        let instances: Vec<Instance> = (mono.items.iter())
            .filter_map(|item| match *item {
                MonoItem::Fn(instance) if !matches!(instance.def, InstanceDef::Intrinsic(_)) => {
                    Some(instance)
                }
                _ => None,
            })
            .collect();
        let imports = mono.imports.clone();
        let indices = (imports.iter().chain(&instances).enumerate())
            .map(|(index, &instance)| (instance, index as u32))
            .collect();
        Functions {
            imports,
            instances,
            indices,
            builtins: Vec::new(),
            table: Vec::new(),
        }
    }

    /// The table slot of `instance`, a function pointer to it.
    pub fn table_slot(&mut self, instance: Instance) -> u32 {
        let position = match self.table.iter().position(|&i| i == instance) {
            Some(position) => position,
            None => {
                self.table.push(instance);
                self.table.len() - 1
            }
        };
        // Slot 0 stays empty: no function pointer is null.
        position as u32 + 1
    }

    /// The index of `instance`, which collection found (an import or a
    /// function of the module).
    pub fn index(&self, instance: Instance) -> u32 {
        *(self.indices.get(&instance)).expect("calls are of collected instances")
    }

    /// The index of `builtin`, which the module has from now on.
    pub fn builtin(&mut self, builtin: Builtin) -> u32 {
        let position = match self.builtins.iter().position(|&b| b == builtin) {
            Some(position) => position,
            None => {
                self.builtins.push(builtin);
                self.builtins.len() - 1
            }
        };
        (self.imports.len() + self.instances.len() + position) as u32
    }

    /// Completes `module`, which has the instances' functions: the
    /// builtins called, after them, and the table.
    pub fn finish(&mut self, module: &mut Module) {
        let mut next = 0;
        // Writing one may call others.
        while let Some(&builtin) = self.builtins.get(next) {
            let function = builtin.function(self, module);
            module.functions.push(function);
            next += 1;
        }
        module.table = self.table.iter().map(|&i| self.index(i)).collect();
    }
}

/// The module of the collected items `mono`, exporting `exports` by their
/// names, and for an executable its `entry` as `_start`.
pub fn codegen_module(
    ev: &mut Evaluator<'_, '_>,
    mono: &MonoItems,
    exports: &[(String, Instance)],
    entry: Option<Entry>,
) -> Module {
    let mut functions = Functions::of(mono);
    let mut memory = MemoryLayout::default();
    let mut module = new_module();
    add_imports(ev, &functions, &mut module);
    for index in 0..functions.instances.len() {
        let instance = functions.instances[index];
        let function = lower_function(ev, mono, &mut functions, &mut memory, &mut module, instance);
        module.functions.push(function);
    }
    let start = entry.map(|entry| entry::start_function(ev, &mut functions, &mut module, entry));
    write_memory(ev, &mut functions, &memory, &mut module);
    functions.finish(&mut module);
    // After the builtins, which `_start` does not call.
    if let Some(start) = start {
        module.exports.push(Export {
            name: entry::START.to_owned(),
            kind: ExportKind::Func,
            index: (module.imports.len() + module.functions.len()) as u32,
        });
        module.functions.push(start);
    }
    for (name, instance) in exports {
        module.exports.push(Export {
            name: name.clone(),
            kind: ExportKind::Func,
            index: functions.index(*instance),
        });
    }
    module.exports.push(Export {
        name: "memory".to_owned(),
        kind: ExportKind::Memory,
        index: 0,
    });
    module
}

/// Adds the functions the host provides to `module`'s imports, in the
/// order `functions` numbers them: each from its block's wasm module, by
/// its name, with the wasm signature of its C ABI.
pub fn add_imports(ev: &mut Evaluator<'_, '_>, functions: &Functions, module: &mut Module) {
    for &instance in &functions.imports {
        let InstanceDef::Item(CallableId::Fn(id)) = instance.def else {
            unreachable!("imports are functions of `extern` blocks")
        };
        let function = &ev.cx.hir.functions[id];
        let foreign = function
            .foreign
            .as_ref()
            .expect("an import is a foreign function");
        let (module_name, name) = (foreign.module.clone(), function.name.as_str().to_owned());
        let abi =
            crate::abi::fn_abi_of_instance(ev, instance).expect("an import's scalars lay out");
        let ty = module.type_index(abi.wasm_sig());
        module.imports.push(Import {
            module: module_name,
            name,
            ty,
        });
    }
}

/// Writes the global memory the code points into as `module`'s data,
/// its pointers relocated (a function's to its table slot), and sizes the
/// memory.
pub fn write_memory(
    ev: &mut Evaluator<'_, '_>,
    functions: &mut Functions,
    memory: &MemoryLayout,
    module: &mut Module,
) {
    let mut slots = rustc_hash::FxHashMap::default();
    for alloc in memory.functions_pointed_to(&ev.q.eval.globals) {
        let slot = fn_ptr::function_slot(ev, functions, alloc).expect("a function's allocation");
        slots.insert(alloc, slot);
    }
    module.data = memory.data(&ev.q.eval.globals, &mut |alloc| slots[&alloc]);
    module.memory_pages = memory.pages();
}

/// A module with its memory and the shadow stack's pointer
/// (`frame::STACK_POINTER`), before any function. Global memory is placed
/// as code points into it, and written at the end ([`write_memory`]).
pub fn new_module() -> Module {
    let mut module = Module::default();
    let layout = MemoryLayout::default();
    module.memory_pages = layout.pages();
    module.globals.push(Global {
        ty: ValType::I32,
        mutable: true,
        init: Instr::I32Const(STACK_SIZE as i32),
    });
    assert_eq!(module.globals.len() as u32 - 1, frame::STACK_POINTER);
    module
}

/// The wasm function of `instance`, one of `functions`, with its type
/// added to `module` and the global memory it points into placed in
/// `memory`.
pub fn lower_function(
    ev: &mut Evaluator<'_, '_>,
    mono: &MonoItems,
    functions: &mut Functions,
    memory: &mut MemoryLayout,
    module: &mut Module,
    instance: Instance,
) -> Function {
    let body = instance_body(ev, mono, instance);
    function::lower(ev, functions, memory, module, instance, &body)
}

/// The functions `krate` exports, by their paths in it: those collected
/// that it makes available to other crates and that are not generic.
pub fn exported_functions(
    ev: &mut Evaluator<'_, '_>,
    mono: &MonoItems,
    krate: CrateId,
    reachability: &Reachability,
) -> Vec<(String, Instance)> {
    let mut exports = Vec::new();
    for item in &mono.items {
        let MonoItem::Fn(instance) = *item else {
            continue;
        };
        let InstanceDef::Item(CallableId::Fn(id)) = instance.def else {
            continue;
        };
        let def = VisDef::Def(DefId::Fn(id));
        let module = def.parent_module(ev.cx.hir);
        if ev.cx.hir.modules[module].krate == krate
            && reachability.is_reachable_non_generic(ev.cx, def)
        {
            let name = bluing_mir::mono::print::instance(ev.cx, instance);
            exports.push((name, instance));
        }
    }
    exports
}

/// The runtime MIR `instance` runs.
fn instance_body(ev: &mut Evaluator<'_, '_>, mono: &MonoItems, instance: Instance) -> Rc<Body> {
    match instance.def {
        InstanceDef::Item(CallableId::Fn(id)) => {
            let mir = ev
                .runtime_mir(BodyOwner::Fn(id))
                .expect("collected functions have MIR");
            mir.body.clone()
        }
        InstanceDef::CloneShim(_, ty) => mono.shims[&ty].clone(),
        InstanceDef::Item(ctor) => mono.ctors[&ctor].clone(),
        InstanceDef::Intrinsic(_) => unreachable!("intrinsics have no function"),
    }
}
