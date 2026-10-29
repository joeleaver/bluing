//! Visiting MIR, as rustc's `mir::visit`: every local a statement or
//! terminator mentions, with the context it is mentioned in, and every
//! constant. The passes after building (promotion and the analyses it
//! needs) are written on it, so they see the same uses rustc's see.

use super::{
    AssertKind, BasicBlockData, BorrowKind, Constant, Local, Location, Operand, Place, PlaceElem,
    RETURN_PLACE, RawPtrKind, Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
};

/// How a place is mentioned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceContext {
    NonMutatingUse(NonMutatingUseContext),
    MutatingUse(MutatingUseContext),
    NonUse(NonUseContext),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonMutatingUseContext {
    /// Read without being copied: a fake read, a discriminant.
    Inspect,
    Copy,
    Move,
    SharedBorrow,
    FakeBorrow,
    RawBorrow,
    /// The base of a projection that is read.
    Projection,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutatingUseContext {
    /// The destination of an assignment.
    Store,
    /// The destination of a call.
    Call,
    Drop,
    Borrow,
    RawBorrow,
    /// The base of a projection that is written.
    Projection,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonUseContext {
    StorageLive,
    StorageDead,
    PlaceMention,
}

impl PlaceContext {
    /// Whether the place's value is used (read, written or borrowed).
    pub fn is_use(self) -> bool {
        !matches!(self, PlaceContext::NonUse(_))
    }

    pub fn is_drop(self) -> bool {
        self == PlaceContext::MutatingUse(MutatingUseContext::Drop)
    }

    pub fn is_mutating_use(self) -> bool {
        matches!(self, PlaceContext::MutatingUse(_))
    }
}

/// Visits a body's locals and constants. Each `visit_*` method's default
/// visits what is inside with the matching `super_*` method, which an
/// override calls to keep visiting.
pub trait Visitor {
    fn visit_local(&mut self, _local: Local, _context: PlaceContext, _location: Location) {}

    fn visit_constant(&mut self, _constant: &Constant, _location: Location) {}

    fn visit_basic_block(&mut self, block: super::BasicBlock, data: &BasicBlockData) {
        for (index, statement) in data.statements.iter().enumerate() {
            let location = Location {
                block,
                statement_index: index,
            };
            self.visit_statement(statement, location);
        }
        if let Some(terminator) = &data.terminator {
            let location = Location {
                block,
                statement_index: data.statements.len(),
            };
            self.visit_terminator(terminator, location);
        }
    }

    fn visit_statement(&mut self, statement: &Statement, location: Location) {
        self.super_statement(statement, location);
    }

    fn super_statement(&mut self, statement: &Statement, location: Location) {
        match &statement.kind {
            StatementKind::Assign(place, rvalue) => self.visit_assign(place, rvalue, location),
            StatementKind::FakeRead(_, place) => {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect);
                self.visit_place(place, context, location);
            }
            &StatementKind::StorageLive(local) => {
                let context = PlaceContext::NonUse(NonUseContext::StorageLive);
                self.visit_local(local, context, location);
            }
            &StatementKind::StorageDead(local) => {
                let context = PlaceContext::NonUse(NonUseContext::StorageDead);
                self.visit_local(local, context, location);
            }
            StatementKind::PlaceMention(place) => {
                let context = PlaceContext::NonUse(NonUseContext::PlaceMention);
                self.visit_place(place, context, location);
            }
            StatementKind::Nop => {}
        }
    }

    fn visit_assign(&mut self, place: &Place, rvalue: &Rvalue, location: Location) {
        self.super_assign(place, rvalue, location);
    }

    fn super_assign(&mut self, place: &Place, rvalue: &Rvalue, location: Location) {
        let context = PlaceContext::MutatingUse(MutatingUseContext::Store);
        self.visit_place(place, context, location);
        self.visit_rvalue(rvalue, location);
    }

    fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
        self.super_terminator(terminator, location);
    }

    fn super_terminator(&mut self, terminator: &Terminator, location: Location) {
        match &terminator.kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {}
            // `return` moves out of the return place.
            TerminatorKind::Return => {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Move);
                self.visit_local(RETURN_PLACE, context, location);
            }
            TerminatorKind::SwitchInt { discr, .. } => self.visit_operand(discr, location),
            TerminatorKind::Drop { place, .. } => {
                let context = PlaceContext::MutatingUse(MutatingUseContext::Drop);
                self.visit_place(place, context, location);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                self.visit_operand(func, location);
                for arg in args {
                    self.visit_operand(&arg.node, location);
                }
                let context = PlaceContext::MutatingUse(MutatingUseContext::Call);
                self.visit_place(destination, context, location);
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                self.visit_operand(cond, location);
                match &**msg {
                    AssertKind::BoundsCheck { len, index } => {
                        self.visit_operand(len, location);
                        self.visit_operand(index, location);
                    }
                    AssertKind::Overflow(_, lhs, rhs) => {
                        self.visit_operand(lhs, location);
                        self.visit_operand(rhs, location);
                    }
                    AssertKind::OverflowNeg(operand)
                    | AssertKind::DivisionByZero(operand)
                    | AssertKind::RemainderByZero(operand) => self.visit_operand(operand, location),
                }
            }
        }
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        self.super_rvalue(rvalue, location);
    }

    fn super_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        match rvalue {
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::Cast(_, operand, _)
            | Rvalue::UnaryOp(_, operand) => self.visit_operand(operand, location),
            Rvalue::BinaryOp(_, operands) => {
                self.visit_operand(&operands.0, location);
                self.visit_operand(&operands.1, location);
            }
            Rvalue::Aggregate(_, operands) => {
                for operand in operands {
                    self.visit_operand(operand, location);
                }
            }
            Rvalue::Ref(kind, place) => {
                let context = match kind {
                    BorrowKind::Shared => {
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::SharedBorrow)
                    }
                    BorrowKind::Fake(_) => {
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::FakeBorrow)
                    }
                    BorrowKind::Mut { .. } => PlaceContext::MutatingUse(MutatingUseContext::Borrow),
                };
                self.visit_place(place, context, location);
            }
            Rvalue::RawPtr(kind, place) => {
                let context = match kind {
                    RawPtrKind::Mut => PlaceContext::MutatingUse(MutatingUseContext::RawBorrow),
                    RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata => {
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::RawBorrow)
                    }
                };
                self.visit_place(place, context, location);
            }
            Rvalue::Discriminant(place) | Rvalue::CopyForDeref(place) => {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect);
                self.visit_place(place, context, location);
            }
        }
    }

    fn visit_operand(&mut self, operand: &Operand, location: Location) {
        self.super_operand(operand, location);
    }

    fn super_operand(&mut self, operand: &Operand, location: Location) {
        match operand {
            Operand::Copy(place) => {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy);
                self.visit_place(place, context, location);
            }
            Operand::Move(place) => {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Move);
                self.visit_place(place, context, location);
            }
            Operand::Constant(constant) => self.visit_constant(constant, location),
        }
    }

    fn visit_place(&mut self, place: &Place, context: PlaceContext, location: Location) {
        self.super_place(place, context, location);
    }

    /// The local in the context of the whole place (a projection's base is
    /// in a projection context), then the locals its indexes read.
    fn super_place(&mut self, place: &Place, mut context: PlaceContext, location: Location) {
        if !place.projection.is_empty() && context.is_use() {
            context = if context.is_mutating_use() {
                PlaceContext::MutatingUse(MutatingUseContext::Projection)
            } else {
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Projection)
            };
        }
        self.visit_local(place.local, context, location);
        for elem in &place.projection {
            if let &PlaceElem::Index(local) = elem {
                let context = PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy);
                self.visit_local(local, context, location);
            }
        }
    }
}

/// Visits the locals and constants of rvalues and operands to change
/// their locals, as rustc's `MutVisitor` does where promotion moves them
/// into a promoted constant's body.
pub trait MutVisitor {
    fn visit_local(&mut self, local: &mut Local);

    fn visit_constant(&mut self, _constant: &Constant) {}

    fn visit_rvalue(&mut self, rvalue: &mut Rvalue) {
        match rvalue {
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::Cast(_, operand, _)
            | Rvalue::UnaryOp(_, operand) => self.visit_operand(operand),
            Rvalue::BinaryOp(_, operands) => {
                self.visit_operand(&mut operands.0);
                self.visit_operand(&mut operands.1);
            }
            Rvalue::Aggregate(_, operands) => {
                for operand in operands {
                    self.visit_operand(operand);
                }
            }
            Rvalue::Ref(_, place)
            | Rvalue::RawPtr(_, place)
            | Rvalue::Discriminant(place)
            | Rvalue::CopyForDeref(place) => {
                self.visit_place(place);
            }
        }
    }

    fn visit_operand(&mut self, operand: &mut Operand) {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.visit_place(place),
            Operand::Constant(constant) => self.visit_constant(constant),
        }
    }

    fn visit_place(&mut self, place: &mut Place) {
        self.visit_local(&mut place.local);
        for elem in &mut place.projection {
            if let PlaceElem::Index(local) = elem {
                self.visit_local(local);
            }
        }
    }
}

/// Calls `f` with each place of `statement`, in the order rustc's
/// `MutVisitor` visits them (an assignment's destination first).
pub fn places_in_statement_mut(statement: &mut StatementKind, f: &mut impl FnMut(&mut Place)) {
    match statement {
        StatementKind::Assign(place, rvalue) => {
            f(place);
            places_in_rvalue_mut(rvalue, f);
        }
        StatementKind::FakeRead(_, place) | StatementKind::PlaceMention(place) => f(place),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
    }
}

fn places_in_rvalue_mut(rvalue: &mut Rvalue, f: &mut impl FnMut(&mut Place)) {
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand) => places_in_operand_mut(operand, f),
        Rvalue::BinaryOp(_, operands) => {
            places_in_operand_mut(&mut operands.0, f);
            places_in_operand_mut(&mut operands.1, f);
        }
        Rvalue::Aggregate(_, operands) => {
            for operand in operands {
                places_in_operand_mut(operand, f);
            }
        }
        Rvalue::Ref(_, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Discriminant(place)
        | Rvalue::CopyForDeref(place) => f(place),
    }
}

fn places_in_operand_mut(operand: &mut Operand, f: &mut impl FnMut(&mut Place)) {
    if let Operand::Copy(place) | Operand::Move(place) = operand {
        f(place);
    }
}

/// Calls `f` with each place of `terminator`, in the order rustc's
/// `MutVisitor` visits them.
pub fn places_in_terminator_mut(terminator: &mut TerminatorKind, f: &mut impl FnMut(&mut Place)) {
    match terminator {
        TerminatorKind::Goto { .. }
        | TerminatorKind::UnwindResume
        | TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. } => {}
        TerminatorKind::SwitchInt { discr, .. } => places_in_operand_mut(discr, f),
        TerminatorKind::Drop { place, .. } => f(place),
        TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } => {
            places_in_operand_mut(func, f);
            for arg in args {
                places_in_operand_mut(&mut arg.node, f);
            }
            f(destination);
        }
        TerminatorKind::Assert { cond, msg, .. } => {
            places_in_operand_mut(cond, f);
            match &mut **msg {
                AssertKind::BoundsCheck { len, index } => {
                    places_in_operand_mut(len, f);
                    places_in_operand_mut(index, f);
                }
                AssertKind::Overflow(_, lhs, rhs) => {
                    places_in_operand_mut(lhs, f);
                    places_in_operand_mut(rhs, f);
                }
                AssertKind::OverflowNeg(operand)
                | AssertKind::DivisionByZero(operand)
                | AssertKind::RemainderByZero(operand) => places_in_operand_mut(operand, f),
            }
        }
    }
}
