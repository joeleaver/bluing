//! Gathering move data, as rustc's `move_paths/builder.rs`: every
//! argument is initialized on entry; each statement and terminator
//! records the paths it moves out of (an operand moved, a local whose
//! storage dies) and the places it initializes (an assignment, a call's
//! result where it returns), making move paths as it finds them.

use bluing_ty::TyCx;
use bluing_ty::ty::{Const, Ty, TyKind};

use super::{
    Init, InitKind, InitLocation, LocationMap, LookupResult, MoveData, MoveOut, MoveOutIndex,
    MovePath, MovePathIndex, MovePathLookup, MoveSubPath, MoveSubPathResult, UnDerefer,
};
use crate::dataflow::Idx;
use crate::mir::{
    BasicBlock, Body, Local, LocalInfo, Location, Operand, Place, PlaceElem, PlaceTy, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
};

struct MoveDataBuilder<'b, 'cx, 'f> {
    cx: &'b mut TyCx<'cx>,
    body: &'b Body,
    loc: Location,
    data: MoveData,
    filter: &'f mut dyn FnMut(&mut TyCx<'_>, Ty) -> bool,
}

pub(super) fn gather_moves(
    cx: &mut TyCx<'_>,
    body: &Body,
    filter: &mut dyn FnMut(&mut TyCx<'_>, Ty) -> bool,
) -> MoveData {
    let mut data = MoveData {
        move_paths: Vec::new(),
        moves: Vec::new(),
        loc_map: LocationMap::new(body),
        path_map: Vec::new(),
        rev_lookup: MovePathLookup {
            locals: Vec::new(),
            projections: Default::default(),
            un_derefer: UnDerefer::default(),
        },
        inits: Vec::new(),
        init_loc_map: LocationMap::new(body),
        init_path_map: Vec::new(),
    };
    for (index, decl) in body.local_decls.iter().enumerate() {
        let path = (decl.info != LocalInfo::DerefTemp && filter(cx, decl.ty))
            .then(|| new_move_path(&mut data, None, Place::local(Local(index as u32))));
        data.rev_lookup.locals.push(path);
    }
    let mut builder = MoveDataBuilder {
        cx,
        body,
        loc: Location {
            block: BasicBlock(0),
            statement_index: 0,
        },
        data,
        filter,
    };
    builder.gather_args();
    for (index, block) in body.basic_blocks.iter().enumerate() {
        let block_id = BasicBlock::new(index);
        for (statement_index, statement) in block.statements.iter().enumerate() {
            builder.loc = Location {
                block: block_id,
                statement_index,
            };
            builder.gather_statement(statement);
        }
        builder.loc = body.terminator_loc(block_id);
        builder.gather_terminator(block.terminator());
    }
    builder.data
}

fn new_move_path(
    data: &mut MoveData,
    parent: Option<MovePathIndex>,
    place: Place,
) -> MovePathIndex {
    let path = MovePathIndex::new(data.move_paths.len());
    let next_sibling =
        parent.and_then(|parent| data.move_paths[parent.index()].first_child.replace(path));
    data.move_paths.push(MovePath {
        next_sibling,
        first_child: None,
        parent,
        place,
    });
    data.path_map.push(Vec::new());
    data.init_path_map.push(Vec::new());
    path
}

impl MoveDataBuilder<'_, '_, '_> {
    /// The move path of `place` (made, with its ancestors, if it has
    /// none), passed to `on_move`; none for a place behind a reference or
    /// pointer, an index or an element of a slice, or what the filter
    /// leaves out. A subslice of an array is each of its elements.
    fn move_path_for(&mut self, place: &Place, on_move: &mut dyn FnMut(&mut Self, MovePathIndex)) {
        let Some(mut base) = self.data.rev_lookup.find_local(place.local) else {
            return;
        };
        let projections = self.data.rev_lookup.un_derefer.iter_projections(place);
        for (prefix, elem) in projections {
            let prefix_ty = prefix.ty(&self.body.local_decls, &mut self.cx.interner).ty;
            let kind = self.cx.interner.kind(prefix_ty).clone();
            let move_elem = match MoveSubPath::of(&elem) {
                MoveSubPathResult::One(move_elem) => {
                    match move_elem {
                        // Moving out from behind a reference or pointer is
                        // checked by the borrow checker (no `Box` yet).
                        MoveSubPath::Deref => match kind {
                            TyKind::Ref(..) | TyKind::RawPtr(..) => return,
                            _ => unreachable!("a dereference of a reference or pointer"),
                        },
                        // A field of a type with a destructor has no path
                        // of its own; no type has one until `Drop`
                        // (milestone 6).
                        MoveSubPath::Field(_) => {
                            debug_assert!(matches!(kind, TyKind::Adt(..) | TyKind::Tuple(_)));
                        }
                        MoveSubPath::ConstantIndex(_) => match kind {
                            TyKind::Slice(_) => return,
                            TyKind::Array(..) => {}
                            _ => unreachable!("a constant index of an array or slice"),
                        },
                        MoveSubPath::Downcast(_) => {}
                    }
                    move_elem
                }
                MoveSubPathResult::Subslice { from, to } => {
                    let TyKind::Array(element, Const::Value(len)) = kind else {
                        unreachable!("a subslice from the start of an array");
                    };
                    if !(self.filter)(self.cx, element) {
                        return;
                    }
                    for offset in from..to {
                        let elem = PlaceElem::ConstantIndex {
                            offset,
                            min_length: len as u64,
                            from_end: false,
                        };
                        let path =
                            self.add_move_path(base, MoveSubPath::ConstantIndex(offset), || {
                                prefix.project(elem.clone())
                            });
                        on_move(self, path);
                    }
                    return;
                }
                MoveSubPathResult::Stop => return,
            };
            let elem_ty = PlaceTy::from_ty(prefix_ty)
                .projection_ty(&elem, &mut self.cx.interner)
                .ty;
            if !(self.filter)(self.cx, elem_ty) {
                return;
            }
            base = self.add_move_path(base, move_elem, || prefix.project(elem.clone()));
        }
        on_move(self, base);
    }

    fn add_move_path(
        &mut self,
        base: MovePathIndex,
        elem: MoveSubPath,
        place: impl FnOnce() -> Place,
    ) -> MovePathIndex {
        if let Some(&path) = self.data.rev_lookup.projections.get(&(base, elem)) {
            return path;
        }
        let path = new_move_path(&mut self.data, Some(base), place());
        self.data.rev_lookup.projections.insert((base, elem), path);
        path
    }

    fn create_move_path(&mut self, place: &Place) {
        self.move_path_for(place, &mut |_, _| {});
    }

    fn gather_args(&mut self) {
        for arg in 1..=self.body.arg_count {
            let arg = Local(arg as u32);
            if let Some(path) = self.data.rev_lookup.find_local(arg) {
                let init = super::InitIndex::new(self.data.inits.len());
                self.data.inits.push(Init {
                    path,
                    kind: InitKind::Deep,
                    location: InitLocation::Argument(arg),
                });
                self.data.init_path_map[path.index()].push(init);
            }
        }
    }

    fn gather_statement(&mut self, statement: &Statement) {
        match &statement.kind {
            StatementKind::Assign(place, Rvalue::CopyForDeref(reffed)) => {
                let local = place.as_local().expect("a deref temporary");
                let lookup = &mut self.data.rev_lookup;
                lookup.un_derefer.insert(local, reffed.clone());
                let base_local = lookup.un_derefer.deref_chain(local)[0].local;
                lookup.locals[local.index()] = lookup.locals[base_local.index()];
            }
            StatementKind::Assign(place, rvalue) => {
                self.create_move_path(place);
                self.gather_init(place, InitKind::Deep);
                self.gather_rvalue(rvalue);
            }
            StatementKind::FakeRead(_, place) => self.create_move_path(place),
            StatementKind::StorageLive(_) => {}
            &StatementKind::StorageDead(local) => {
                // Moving out of a deref temporary would be moving out of
                // what it points to.
                if self.body.local(local).info != LocalInfo::DerefTemp {
                    self.gather_move(&Place::local(local));
                }
            }
            StatementKind::PlaceMention(_) | StatementKind::Nop => {}
        }
    }

    fn gather_rvalue(&mut self, rvalue: &Rvalue) {
        match rvalue {
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::Cast(_, operand, _)
            | Rvalue::UnaryOp(_, operand) => self.gather_operand(operand),
            Rvalue::BinaryOp(_, operands) => {
                self.gather_operand(&operands.0);
                self.gather_operand(&operands.1);
            }
            Rvalue::Aggregate(_, operands) => operands.iter().for_each(|o| self.gather_operand(o)),
            Rvalue::CopyForDeref(_) => unreachable!("handled with its assignment"),
            Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Discriminant(_) => {}
        }
    }

    fn gather_terminator(&mut self, terminator: &Terminator) {
        match &terminator.kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. }
            | TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable
            | TerminatorKind::Drop { .. } => {}
            TerminatorKind::Assert { cond, .. } => self.gather_operand(cond),
            TerminatorKind::SwitchInt { discr, .. } => self.gather_operand(discr),
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                self.gather_operand(func);
                for arg in args {
                    self.gather_operand(&arg.node);
                }
                if target.is_some() {
                    self.create_move_path(destination);
                    self.gather_init(destination, InitKind::NonPanicPathOnly);
                }
            }
        }
    }

    fn gather_operand(&mut self, operand: &Operand) {
        if let Operand::Move(place) = operand {
            self.gather_move(place);
        }
    }

    fn gather_move(&mut self, place: &Place) {
        self.move_path_for(place, &mut |this, path| this.record_move(path));
    }

    fn record_move(&mut self, path: MovePathIndex) {
        let move_out = MoveOutIndex::new(self.data.moves.len());
        self.data.moves.push(MoveOut {
            path,
            source: self.loc,
        });
        self.data.path_map[path.index()].push(move_out);
        self.data.loc_map.push(self.loc, move_out);
    }

    fn gather_init(&mut self, place: &Place, kind: InitKind) {
        if let LookupResult::Exact(path) = self.data.rev_lookup.find(place) {
            let init = super::InitIndex::new(self.data.inits.len());
            self.data.inits.push(Init {
                location: InitLocation::Statement(self.loc),
                path,
                kind,
            });
            self.data.init_path_map[path.index()].push(init);
            self.data.init_loc_map.push(self.loc, init);
        }
    }
}
