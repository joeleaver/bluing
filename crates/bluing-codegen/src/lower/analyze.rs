//! Which locals are wasm locals and which need memory: rustc's
//! `rustc_codegen_ssa/src/mir/analyze.rs` (`non_ssa_locals`), but for
//! wasm, whose locals can be assigned again. A local of a scalar or
//! scalar pair layout is an operand (one or two values in wasm locals)
//! unless it needs a place: it is borrowed, written through a projection,
//! read through a projection an operand cannot take, or dropped with a
//! destructor. rustc also puts in memory a local assigned twice, or read
//! where its one assignment does not dominate the read, since LLVM's
//! values are assigned once; a wasm local has no such limit.

use std::rc::Rc;

use bluing_mir::interpret::Evaluator;
use bluing_mir::mir::visit::{
    MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext, Visitor,
};
use bluing_mir::mir::{Body, Local, Location, Place, PlaceElem, Rvalue};
use bluing_mir::mono::instance;
use bluing_ty::layout::{BackendRepr, Layout, Variants};
use bluing_ty::ty::Substs;

use crate::stackify::Cfg;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    /// Of a zero-sized type: nothing to hold.
    Zst,
    /// Needs a place in memory.
    Memory,
    /// Of a scalar or scalar pair layout, neither defined nor used.
    Unused,
    /// Its value, in wasm locals.
    Operand,
}

/// The kind of each local of `body` running with `substs`, from the
/// blocks that run (`cfg`).
pub fn local_kinds(
    ev: &mut Evaluator<'_, '_>,
    body: &Body,
    substs: Substs,
    cfg: &Cfg,
) -> Vec<LocalKind> {
    let mut layouts = Vec::new();
    let mut kinds = Vec::new();
    for decl in &body.local_decls {
        let layout = layout_of(ev, decl.ty, substs);
        kinds.push(if layout.is_zst() {
            LocalKind::Zst
        } else {
            LocalKind::Unused
        });
        layouts.push(layout);
    }
    let mut analyzer = LocalAnalyzer {
        ev,
        body,
        substs,
        layouts,
        kinds,
    };
    // Arguments are defined by the call.
    for index in 1..=body.arg_count {
        analyzer.define(Local(index as u32));
    }
    for block in cfg.reverse_postorder() {
        analyzer.visit_basic_block(block, body.block(block));
    }
    analyzer.kinds
}

/// The layout of `ty` of a body running with `substs`; collection laid out
/// every type of the code it collects.
pub fn layout_of(ev: &mut Evaluator<'_, '_>, ty: bluing_ty::ty::Ty, substs: Substs) -> Rc<Layout> {
    let ty = instance::monomorphize(ev, ty, substs);
    (ev.env.layout_of(ev.cx, ev.q, ty)).expect("collected code's types are laid out")
}

/// Whether a value of `layout` is held as one or two wasm values (rustc's
/// `is_backend_immediate` and `is_backend_scalar_pair`).
pub fn is_operand_layout(layout: &Layout) -> bool {
    matches!(
        layout.backend_repr,
        BackendRepr::Scalar(_) | BackendRepr::ScalarPair(..)
    )
}

struct LocalAnalyzer<'a, 'e, 'cx> {
    ev: &'a mut Evaluator<'e, 'cx>,
    body: &'a Body,
    substs: Substs,
    layouts: Vec<Rc<Layout>>,
    kinds: Vec<LocalKind>,
}

impl LocalAnalyzer<'_, '_, '_> {
    fn define(&mut self, local: Local) {
        let kind = &mut self.kinds[local.index()];
        if *kind == LocalKind::Unused {
            *kind = if is_operand_layout(&self.layouts[local.index()]) {
                LocalKind::Operand
            } else {
                LocalKind::Memory
            };
        }
    }

    fn process_place(&mut self, place: &Place, context: PlaceContext, location: Location) {
        if !place.projection.is_empty() {
            const COPY_CONTEXT: PlaceContext =
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy);
            // An index is the only projection that reads other locals.
            for elem in &place.projection {
                if let PlaceElem::Index(index) = *elem {
                    self.visit_local(index, COPY_CONTEXT, location);
                }
            }
            if self.kinds[place.local.index()] == LocalKind::Memory {
                return;
            }
            // Through a pointer only the pointer is read (runtime MIR
            // dereferences only first).
            if place.projection[0] == PlaceElem::Deref {
                self.visit_local(place.local, COPY_CONTEXT, location);
                return;
            }
            if context.is_mutating_use() {
                // Any projection written needs a place to write.
                let context = PlaceContext::MutatingUse(MutatingUseContext::Projection);
                self.visit_local(place.local, context, location);
                return;
            }
            // Only the projections an operand can take (rustc's
            // `maybe_codegen_consume_direct`): fields, and the one variant
            // of a layout with one.
            let mut layout = self.layouts[place.local.index()].clone();
            for elem in &place.projection {
                layout = match *elem {
                    PlaceElem::Field(_, ty) => layout_of(self.ev, ty, self.substs),
                    PlaceElem::Downcast(variant)
                        if matches!(layout.variants, Variants::Single { index }
                            if index == variant_index(self.ev, variant)) =>
                    {
                        layout
                    }
                    _ => {
                        self.kinds[place.local.index()] = LocalKind::Memory;
                        return;
                    }
                };
            }
        }
        // What an operand cannot be, such as borrowed, is checked even
        // with projections it can take.
        self.visit_local(place.local, context, location);
    }
}

/// The index of `variant` in its enum.
pub fn variant_index(ev: &Evaluator<'_, '_>, variant: bluing_hir::VariantId) -> u32 {
    let hir = ev.cx.hir;
    let parent = hir.variants[variant].parent;
    let index = (hir.enums[parent].variants.iter())
        .position(|&other| other == variant)
        .expect("a variant is one of its enum's");
    index as u32
}

impl Visitor for LocalAnalyzer<'_, '_, '_> {
    fn visit_assign(&mut self, place: &Place, rvalue: &Rvalue, location: Location) {
        if let Some(local) = place.as_local() {
            self.define(local);
        } else {
            let context = PlaceContext::MutatingUse(MutatingUseContext::Store);
            self.visit_place(place, context, location);
        }
        self.visit_rvalue(rvalue, location);
    }

    fn visit_place(&mut self, place: &Place, context: PlaceContext, location: Location) {
        self.process_place(place, context, location);
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _location: Location) {
        match context {
            PlaceContext::MutatingUse(MutatingUseContext::Call) => self.define(local),
            PlaceContext::NonUse(
                NonUseContext::StorageLive
                | NonUseContext::StorageDead
                | NonUseContext::PlaceMention,
            ) => {}
            PlaceContext::NonMutatingUse(
                NonMutatingUseContext::Copy
                | NonMutatingUseContext::Move
                | NonMutatingUseContext::Inspect,
            ) => {
                // A read before any definition (in code that does not
                // run) reads the wasm local's zeros, which no valid program
                // can observe.
                self.define(local);
            }
            PlaceContext::MutatingUse(
                MutatingUseContext::Store
                | MutatingUseContext::Borrow
                | MutatingUseContext::RawBorrow
                | MutatingUseContext::Projection,
            )
            | PlaceContext::NonMutatingUse(
                NonMutatingUseContext::SharedBorrow
                | NonMutatingUseContext::FakeBorrow
                | NonMutatingUseContext::RawBorrow
                | NonMutatingUseContext::Projection,
            ) => self.kinds[local.index()] = LocalKind::Memory,
            PlaceContext::MutatingUse(MutatingUseContext::Drop) => {
                if self.kinds[local.index()] != LocalKind::Memory {
                    let ty = self.body.local(local).ty;
                    let ty = instance::monomorphize(self.ev, ty, self.substs);
                    // Only a value with a destructor needs its place.
                    if self.ev.env.needs_drop(self.ev.cx, self.ev.q, ty) {
                        self.kinds[local.index()] = LocalKind::Memory;
                    }
                }
            }
        }
    }
}
