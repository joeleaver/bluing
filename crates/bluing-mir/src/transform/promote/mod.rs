//! Promotion, as rustc's `promote_consts.rs`: a borrow of a temporary
//! whose value is a constant expression (`&5`, `&[1, 2]`, `&None`) gets
//! its own body, a promoted constant, which is evaluated once and lives
//! as long as the program; the borrow becomes one of that constant's
//! memory. A temporary qualifies when it is assigned once, from operands
//! that qualify, by an operation that cannot fail, and holds nothing with
//! interior mutability or to drop; in constants and statics also by a
//! call of a `const fn` that surely runs (one in a block every evaluation
//! that finishes goes through).
//!
//! `collect_temps_and_candidates` finds the temporaries and borrows,
//! `validate` decides which borrows can be promoted, and `promoter` moves
//! them into their bodies.

mod promoter;
mod validate;

use crate::mir::visit::{MutatingUseContext, PlaceContext, Visitor};
use crate::mir::{Body, Local, LocalInfo, Location, Rvalue, Statement, StatementKind, Terminator};

pub use promoter::promote_candidates;
pub use validate::validate_candidates;

/// What is known of a local, as candidates are collected and promoted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TempState {
    /// Not mentioned.
    Undefined,
    /// Assigned once (at `location`), and since used `uses` times by
    /// reads and borrows; `validated` once its value is known to be
    /// promotable.
    Defined {
        location: Location,
        uses: usize,
        validated: bool,
    },
    /// Anything else: not promotable.
    Unpromotable,
    /// Moved into a promoted body; what assigns it goes.
    PromotedOut,
}

/// The kind of a local, as rustc's `LocalKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalKind {
    ReturnPointer,
    Arg,
    /// Every other local, variables too.
    Temp,
}

fn local_kind(body: &Body, local: Local) -> LocalKind {
    if local.index() == 0 {
        LocalKind::ReturnPointer
    } else if local.index() <= body.arg_count {
        LocalKind::Arg
    } else {
        LocalKind::Temp
    }
}

/// The statement or terminator at `location`.
enum StmtOrTerm<'b> {
    Statement(&'b Statement),
    Terminator(&'b Terminator),
}

fn stmt_at(body: &Body, location: Location) -> StmtOrTerm<'_> {
    let block = body.block(location.block);
    match block.statements.get(location.statement_index) {
        Some(statement) => StmtOrTerm::Statement(statement),
        None => StmtOrTerm::Terminator(block.terminator()),
    }
}

/// The value a statement assigns.
fn assigned_rvalue(statement: &Statement) -> &Rvalue {
    match &statement.kind {
        StatementKind::Assign(_, rvalue) => rvalue,
        other => unreachable!("{other:?} defines a temporary"),
    }
}

struct Collector<'c> {
    body: &'c Body,
    temps: Vec<TempState>,
    /// The borrows, by where they are.
    candidates: Vec<Location>,
}

impl Visitor for Collector<'_> {
    fn visit_local(&mut self, local: Local, context: PlaceContext, location: Location) {
        // Only temporaries and the return place.
        match local_kind(self.body, local) {
            LocalKind::Arg => return,
            LocalKind::Temp
                if matches!(
                    self.body.local(local).info,
                    LocalInfo::User { .. } | LocalInfo::RefForGuard(_)
                ) =>
            {
                return;
            }
            LocalKind::ReturnPointer | LocalKind::Temp => {}
        }
        // A promoted value is constant, so its drop does nothing.
        if context.is_drop() || !context.is_use() {
            return;
        }
        let temp = &mut self.temps[local.index()];
        *temp = match *temp {
            TempState::Undefined => match context {
                PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call) => {
                    TempState::Defined {
                        location,
                        uses: 0,
                        validated: false,
                    }
                }
                _ => TempState::Unpromotable,
            },
            TempState::Defined { ref mut uses, .. } => {
                // Mutable borrows too: `&mut []` is promoted.
                let allowed = matches!(
                    context,
                    PlaceContext::MutatingUse(MutatingUseContext::Borrow)
                        | PlaceContext::NonMutatingUse(_)
                );
                if allowed {
                    *uses += 1;
                    return;
                }
                TempState::Unpromotable
            }
            TempState::Unpromotable | TempState::PromotedOut => TempState::Unpromotable,
        };
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        self.super_rvalue(rvalue, location);
        if let Rvalue::Ref(..) = rvalue {
            self.candidates.push(location);
        }
    }
}

/// What each local of `body` is, and its borrows, in reverse postorder.
pub fn collect_temps_and_candidates(body: &Body) -> (Vec<TempState>, Vec<Location>) {
    let mut collector = Collector {
        body,
        temps: vec![TempState::Undefined; body.local_decls.len()],
        candidates: Vec::new(),
    };
    for block in body.reverse_postorder() {
        collector.visit_basic_block(block, body.block(block));
    }
    (collector.temps, collector.candidates)
}
