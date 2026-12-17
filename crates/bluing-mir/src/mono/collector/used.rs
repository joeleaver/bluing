//! What the blocks of an instance's MIR that run use, as rustc's
//! `MirUsedCollector`.

use bluing_base::FileId;
use bluing_ty::ty::Substs;

use super::{Collector, Found, Span, source_range, visit_drop_use};
use crate::interpret::Evaluator;
use crate::mir::visit::Visitor;
use crate::mir::{
    Body, CastKind, Constant, Location, PointerCoercion, Rvalue, Terminator, TerminatorKind,
};
use crate::mono::instance;
use crate::mono::mentioned::MentionedItem;

/// Finds what an instance's MIR uses (rustc's `MirUsedCollector`).
pub(super) struct UsedCollector<'a, 'e, 'cx> {
    pub ev: &'a mut Evaluator<'e, 'cx>,
    pub collector: &'a mut Collector,
    pub body: &'a Body,
    pub file: FileId,
    pub substs: Substs,
    pub used: &'a mut Found,
    /// The mentioned items found here already, which need no second look.
    pub used_mentioned: Vec<MentionedItem>,
}

impl UsedCollector<'_, '_, '_> {
    fn span(&self, location: Location) -> Span {
        Some((self.file, source_range(self.body, location)))
    }
}

impl Visitor for UsedCollector<'_, '_, '_> {
    fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        if let Rvalue::Cast(
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
            operand,
            _,
        ) = rvalue
        {
            let ty = operand.ty(&self.body.local_decls, &mut self.ev.cx.interner);
            self.used_mentioned.push(MentionedItem::Fn(ty));
            let ty = instance::monomorphize(self.ev, ty, self.substs);
            let span = self.span(location);
            self.collector
                .visit_fn_use(self.ev, ty, false, span, self.used);
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_constant(&mut self, constant: &Constant, location: Location) {
        let span = self.span(location);
        for pointer in self.collector.eval_constant(self.ev, constant, self.substs) {
            self.collector
                .collect_alloc(self.ev, pointer, span, self.used);
        }
    }

    fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
        match &terminator.kind {
            TerminatorKind::Call { func, .. } => {
                let ty = func.ty(&self.body.local_decls, &mut self.ev.cx.interner);
                self.used_mentioned.push(MentionedItem::Fn(ty));
                let ty = instance::monomorphize(self.ev, ty, self.substs);
                let span = self.span(location);
                self.collector
                    .visit_fn_use(self.ev, ty, true, span, self.used);
            }
            TerminatorKind::Drop { place, .. } => {
                let ty = place
                    .ty(&self.body.local_decls, &mut self.ev.cx.interner)
                    .ty;
                self.used_mentioned.push(MentionedItem::Drop(ty));
                let ty = instance::monomorphize(self.ev, ty, self.substs);
                visit_drop_use(self.ev, ty);
            }
            _ => {}
        }
        self.super_terminator(terminator, location);
    }
}
