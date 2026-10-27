//! Move paths, as rustc's `rustc_mir_dataflow::move_paths`: the places a
//! body moves out of or initializes whose type needs dropping, as a tree
//! (a local, its fields, an array's elements by constant index, an enum's
//! variants), and where each is moved out of and initialized.

use rustc_hash::FxHashMap;

use bluing_hir::VariantId;
use bluing_ty::ty::{Const, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::BodyEnv;

use crate::mir::{
    Body, Local, LocalInfo, Location, Operand, Place, PlaceElem, PlaceTy, Rvalue, StatementKind,
    TerminatorKind,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MovePathIndex(pub u32);

impl MovePathIndex {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A place in the tree; its children are linked from the newest.
#[derive(Clone, Debug)]
pub struct MovePath {
    pub next_sibling: Option<MovePathIndex>,
    pub first_child: Option<MovePathIndex>,
    pub place: Place,
}

/// How a move path extends its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum MoveSubPath {
    Deref,
    Field(usize),
    ConstantIndex(u64),
    Downcast(VariantId),
}

enum MoveSubPathResult {
    One(MoveSubPath),
    Subslice {
        from: u64,
        to: u64,
    },
    /// The place has no move path of its own (an index).
    Stop,
}

impl MoveSubPath {
    fn of(elem: &PlaceElem) -> MoveSubPathResult {
        MoveSubPathResult::One(match *elem {
            PlaceElem::Deref => MoveSubPath::Deref,
            PlaceElem::Field(index, _) => MoveSubPath::Field(index),
            PlaceElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => MoveSubPath::ConstantIndex(offset),
            PlaceElem::Downcast(variant) => MoveSubPath::Downcast(variant),
            PlaceElem::Index(_)
            | PlaceElem::ConstantIndex { from_end: true, .. }
            | PlaceElem::Subslice { from_end: true, .. } => return MoveSubPathResult::Stop,
            PlaceElem::Subslice {
                from,
                to,
                from_end: false,
            } => return MoveSubPathResult::Subslice { from, to },
        })
    }
}

/// How an initialization initializes its path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitKind {
    /// The path and everything in it.
    Deep,
    /// Only where a call returns, not where it unwinds.
    NonPanicPathOnly,
}

#[derive(Clone, Copy, Debug)]
pub struct Init {
    pub path: MovePathIndex,
    pub kind: InitKind,
}

#[derive(Clone, Copy, Debug)]
pub enum LookupResult {
    Exact(MovePathIndex),
    /// The place has no move path (it is behind a pointer, or does not
    /// need dropping, or was never moved out of on its own).
    Parent,
}

pub struct MoveData {
    pub move_paths: Vec<MovePath>,
    /// The paths moved out of at each location.
    loc_map: Vec<Vec<Vec<MovePathIndex>>>,
    /// The initializations at each location.
    init_loc_map: Vec<Vec<Vec<Init>>>,
    locals: Vec<Option<MovePathIndex>>,
    projections: FxHashMap<(MovePathIndex, MoveSubPath), MovePathIndex>,
    /// For each deref temporary, the places it was copied from (rustc's
    /// `UnDerefer`): a path through it is one through them.
    deref_chains: FxHashMap<Local, Vec<Place>>,
}

impl MoveData {
    /// The move paths of `body` for the types `needs_drop` says need
    /// dropping, as rustc's `MoveData::gather_moves`.
    pub fn gather_moves(
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        env: &mut BodyEnv,
        body: &Body,
    ) -> MoveData {
        let mut data = MoveData {
            move_paths: Vec::new(),
            loc_map: per_location(body),
            init_loc_map: per_location(body),
            locals: Vec::new(),
            projections: FxHashMap::default(),
            deref_chains: FxHashMap::default(),
        };
        for (index, decl) in body.local_decls.iter().enumerate() {
            let path = (decl.info != LocalInfo::DerefTemp && env.needs_drop(cx, consts, decl.ty))
                .then(|| data.new_move_path(None, Place::local(Local(index as u32))));
            data.locals.push(path);
        }
        let mut builder = Builder {
            cx,
            consts,
            env,
            body,
            data,
            location: Location {
                block: crate::mir::BasicBlock(0),
                statement_index: 0,
            },
        };
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let block_id = crate::mir::BasicBlock(index as u32);
            for (statement_index, statement) in block.statements.iter().enumerate() {
                builder.location = Location {
                    block: block_id,
                    statement_index,
                };
                builder.gather_statement(&statement.kind);
            }
            builder.location = Location {
                block: block_id,
                statement_index: block.statements.len(),
            };
            builder.gather_terminator(&block.terminator().kind);
        }
        builder.data
    }

    fn new_move_path(&mut self, parent: Option<MovePathIndex>, place: Place) -> MovePathIndex {
        let path = MovePathIndex(self.move_paths.len() as u32);
        let next_sibling =
            parent.and_then(|parent| self.move_paths[parent.index()].first_child.replace(path));
        self.move_paths.push(MovePath {
            next_sibling,
            first_child: None,
            place,
        });
        path
    }

    /// The projections of `place`, each with the place it projects, seen
    /// through the deref temporaries it starts from.
    fn projections_of(&self, place: &Place) -> Vec<(Place, PlaceElem)> {
        let mut places: Vec<&Place> = (self.deref_chains.get(&place.local))
            .map(|chain| chain.iter().collect())
            .unwrap_or_default();
        if !place.projection.is_empty() {
            places.push(place);
        }
        places
            .into_iter()
            .flat_map(|place| {
                place
                    .iter_projections()
                    .map(|(prefix, elem)| (prefix, elem.clone()))
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    pub fn find(&self, place: &Place) -> LookupResult {
        let Some(mut result) = self.locals[place.local.index()] else {
            return LookupResult::Parent;
        };
        for (_, elem) in self.projections_of(place) {
            let subpath = match MoveSubPath::of(&elem) {
                MoveSubPathResult::One(kind) => self.projections.get(&(result, kind)),
                MoveSubPathResult::Subslice { .. } | MoveSubPathResult::Stop => None,
            };
            let Some(&subpath) = subpath else {
                return LookupResult::Parent;
            };
            result = subpath;
        }
        LookupResult::Exact(result)
    }

    /// The paths moved out of at `location`.
    pub fn moves_at(&self, location: Location) -> &[MovePathIndex] {
        &self.loc_map[location.block.index()][location.statement_index]
    }

    /// The initializations at `location`.
    pub fn inits_at(&self, location: Location) -> &[Init] {
        &self.init_loc_map[location.block.index()][location.statement_index]
    }

    /// The children of `path`, newest first.
    pub fn children(&self, path: MovePathIndex) -> impl Iterator<Item = MovePathIndex> + '_ {
        std::iter::successors(self.move_paths[path.index()].first_child, |&child| {
            self.move_paths[child.index()].next_sibling
        })
    }

    /// Calls `f` with `path` and each path under it, depth first, as
    /// rustc's `on_all_children_bits`.
    pub fn on_all_children(&self, path: MovePathIndex, f: &mut impl FnMut(MovePathIndex)) {
        f(path);
        for child in self.children(path).collect::<Vec<_>>() {
            self.on_all_children(child, f);
        }
    }

    /// The child of `path` whose last projection satisfies `cond`.
    pub fn child_matching(
        &self,
        path: MovePathIndex,
        cond: impl Fn(&PlaceElem) -> bool,
    ) -> Option<MovePathIndex> {
        self.children(path).find(|&child| {
            (self.move_paths[child.index()].place.projection.last()).is_some_and(&cond)
        })
    }
}

/// An empty list for each location of `body`.
fn per_location<T: Clone>(body: &Body) -> Vec<Vec<Vec<T>>> {
    (body.basic_blocks.iter())
        .map(|block| vec![Vec::new(); block.statements.len() + 1])
        .collect()
}

struct Builder<'b, 'cx> {
    cx: &'b mut TyCx<'cx>,
    consts: &'b mut dyn ConstEval,
    env: &'b mut BodyEnv,
    body: &'b Body,
    data: MoveData,
    location: Location,
}

impl Builder<'_, '_> {
    fn needs_drop(&mut self, ty: Ty) -> bool {
        self.env.needs_drop(self.cx, self.consts, ty)
    }

    /// The move path of `place` (made, with its ancestors, if it has
    /// none), passed to `on_move`; none for a place behind a pointer, an
    /// index into a slice or what does not need dropping. A subslice of
    /// an array is each of its elements.
    fn move_path_for(&mut self, place: &Place, on_move: &mut dyn FnMut(&mut Self, MovePathIndex)) {
        let Some(mut base) = self.data.locals[place.local.index()] else {
            return;
        };
        for (prefix, elem) in self.data.projections_of(place) {
            let prefix_ty = prefix.ty(&self.body.local_decls, &mut self.cx.interner).ty;
            let kind = self.cx.interner.kind(prefix_ty).clone();
            let subpath = match MoveSubPath::of(&elem) {
                MoveSubPathResult::One(MoveSubPath::Deref) => {
                    // Only through a reference or pointer (no `Box` yet).
                    debug_assert!(matches!(kind, TyKind::Ref(..) | TyKind::RawPtr(..)));
                    return;
                }
                MoveSubPathResult::One(MoveSubPath::ConstantIndex(_))
                    if matches!(kind, TyKind::Slice(_)) =>
                {
                    return;
                }
                MoveSubPathResult::One(subpath) => subpath,
                MoveSubPathResult::Subslice { from, to } => {
                    let TyKind::Array(element, Const::Value(len)) = kind else {
                        unreachable!("a subslice from the start of an array");
                    };
                    if !self.needs_drop(element) {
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
            if !self.needs_drop(elem_ty) {
                return;
            }
            base = self.add_move_path(base, subpath, || prefix.project(elem.clone()));
        }
        on_move(self, base);
    }

    fn add_move_path(
        &mut self,
        base: MovePathIndex,
        subpath: MoveSubPath,
        place: impl FnOnce() -> Place,
    ) -> MovePathIndex {
        if let Some(&path) = self.data.projections.get(&(base, subpath)) {
            return path;
        }
        let path = self.data.new_move_path(Some(base), place());
        self.data.projections.insert((base, subpath), path);
        path
    }

    fn gather_statement(&mut self, kind: &StatementKind) {
        match kind {
            StatementKind::Assign(place, Rvalue::CopyForDeref(reffed)) => {
                let local = place.as_local().expect("a deref temporary");
                let mut chain = self
                    .data
                    .deref_chains
                    .remove(&reffed.local)
                    .unwrap_or_default();
                chain.push(reffed.clone());
                let base_local = chain[0].local;
                self.data.deref_chains.insert(local, chain);
                self.data.locals[local.index()] = self.data.locals[base_local.index()];
            }
            StatementKind::Assign(place, rvalue) => {
                self.move_path_for(place, &mut |_, _| {});
                self.gather_init(place, InitKind::Deep);
                self.gather_rvalue(rvalue);
            }
            StatementKind::FakeRead(_, place) => self.move_path_for(place, &mut |_, _| {}),
            &StatementKind::StorageDead(local) => {
                if self.body.local(local).info != LocalInfo::DerefTemp {
                    self.gather_move(&Place::local(local));
                }
            }
            StatementKind::StorageLive(_) | StatementKind::PlaceMention(_) | StatementKind::Nop => {
            }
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

    fn gather_terminator(&mut self, kind: &TerminatorKind) {
        match kind {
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
                args.iter().for_each(|arg| self.gather_operand(arg));
                if target.is_some() {
                    self.move_path_for(destination, &mut |_, _| {});
                    self.gather_init(destination, InitKind::NonPanicPathOnly);
                }
            }
            TerminatorKind::Goto { .. }
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. }
            | TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable
            | TerminatorKind::Drop { .. } => {}
        }
    }

    fn gather_operand(&mut self, operand: &Operand) {
        if let Operand::Move(place) = operand {
            self.gather_move(place);
        }
    }

    fn gather_move(&mut self, place: &Place) {
        let location = self.location;
        self.move_path_for(place, &mut |this, path| {
            this.data.loc_map[location.block.index()][location.statement_index].push(path);
        });
    }

    fn gather_init(&mut self, place: &Place, kind: InitKind) {
        if let LookupResult::Exact(path) = self.data.find(place) {
            let location = self.location;
            self.data.init_loc_map[location.block.index()][location.statement_index]
                .push(Init { path, kind });
        }
    }
}
