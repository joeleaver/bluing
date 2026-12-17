//! Which locals the known-panics lint may propagate values through, as
//! rustc's `CanConstProp`: not one borrowed or dropped (its value may
//! change behind the lint's back), nor one too big; one assigned more
//! than once only within the block that assigns it.

use super::super::interpret::Interp;
use crate::mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use crate::mir::{Body, Local, Location, Place, PlaceElem};

/// The size from which a local is not propagated through, in bytes.
const MAX_ALLOC_LIMIT: u64 = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstPropMode {
    FullConstProp,
    /// Propagated only within the block that assigns it.
    OnlyInsideOwnBlock,
    NoPropagation,
}

struct CanConstProp {
    modes: Vec<ConstPropMode>,
    /// The locals assigned once already (the arguments are on entry).
    found_assignment: Vec<bool>,
}

pub fn can_const_prop(interp: &mut Interp<'_, '_, '_>, body: &Body) -> Vec<ConstPropMode> {
    let modes = (body.local_decls.iter())
        .map(|decl| match interp.layout_of(decl.ty) {
            Ok(layout) if layout.size < MAX_ALLOC_LIMIT => ConstPropMode::FullConstProp,
            // Too big, or of a generic type with no layout.
            _ => ConstPropMode::NoPropagation,
        })
        .collect();
    let mut found_assignment = vec![false; body.local_decls.len()];
    for found in &mut found_assignment[1..=body.arg_count] {
        *found = true;
    }
    let mut visitor = CanConstProp {
        modes,
        found_assignment,
    };
    for (index, block) in body.basic_blocks.iter().enumerate() {
        visitor.visit_basic_block(crate::mir::BasicBlock(index as u32), block);
    }
    visitor.modes
}

impl Visitor for CanConstProp {
    /// The local in the place's own context (a dereference only reads the
    /// pointer), then the locals its indexes read.
    fn visit_place(&mut self, place: &Place, mut context: PlaceContext, location: Location) {
        if place.projection.first() == Some(&PlaceElem::Deref) {
            context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy);
        }
        self.visit_local(place.local, context, location);
        for elem in &place.projection {
            if let &PlaceElem::Index(local) = elem {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy);
                self.visit_local(local, context, location);
            }
        }
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        let index = local.index();
        match context {
            PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call) => {
                if std::mem::replace(&mut self.found_assignment[index], true)
                    && self.modes[index] == ConstPropMode::FullConstProp
                {
                    self.modes[index] = ConstPropMode::OnlyInsideOwnBlock;
                }
            }
            PlaceContext::NonMutatingUse(
                NonMutatingUseContext::Copy
                | NonMutatingUseContext::Move
                | NonMutatingUseContext::Inspect,
            )
            | PlaceContext::NonUse(_) => {}
            PlaceContext::MutatingUse(
                MutatingUseContext::Drop
                | MutatingUseContext::Borrow
                | MutatingUseContext::RawBorrow,
            )
            | PlaceContext::NonMutatingUse(
                NonMutatingUseContext::SharedBorrow
                | NonMutatingUseContext::FakeBorrow
                | NonMutatingUseContext::RawBorrow,
            ) => self.modes[index] = ConstPropMode::NoPropagation,
            PlaceContext::MutatingUse(MutatingUseContext::Projection)
            | PlaceContext::NonMutatingUse(NonMutatingUseContext::Projection) => {
                unreachable!("places keep their own context here")
            }
        }
    }
}
