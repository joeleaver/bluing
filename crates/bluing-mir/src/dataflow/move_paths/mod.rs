//! Move paths, as rustc's `rustc_mir_dataflow::move_paths`: the places a
//! body moves out of or initializes (whose types a filter keeps: all of
//! them for borrow checking, those that need dropping for drop
//! elaboration), as a tree (a local, its fields, an array's elements by
//! constant index, an enum's variants), with every move out of them and
//! every initialization of them, by location and by path.

mod builder;

use rustc_hash::FxHashMap;

use bluing_base::TextRange;
use bluing_hir::VariantId;

use super::lattice::index_type;
use crate::mir::{Body, Local, Location, Place, PlaceElem};

index_type!(
    /// A place in the tree of move paths.
    MovePathIndex
);
index_type!(
    /// A move out of a move path.
    MoveOutIndex
);
index_type!(
    /// An initialization of a move path.
    InitIndex
);

/// A place in the tree; its children are linked from the newest.
#[derive(Clone, Debug)]
pub struct MovePath {
    pub next_sibling: Option<MovePathIndex>,
    pub first_child: Option<MovePathIndex>,
    pub parent: Option<MovePathIndex>,
    pub place: Place,
}

/// A move out of `path` at `source`.
#[derive(Clone, Copy, Debug)]
pub struct MoveOut {
    pub path: MovePathIndex,
    pub source: Location,
}

/// Where an initialization is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitLocation {
    /// An argument, on entry.
    Argument(Local),
    Statement(Location),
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
    pub location: InitLocation,
    pub kind: InitKind,
}

impl Init {
    /// Where the initialization is in the source.
    pub fn range(&self, body: &Body) -> TextRange {
        match self.location {
            InitLocation::Argument(local) => body.local(local).source_info.range,
            InitLocation::Statement(location) => body.source_info(location).range,
        }
    }
}

/// Per location of a body: a list for each statement and terminator.
#[derive(Clone, Debug)]
pub struct LocationMap<T> {
    map: Vec<Vec<Vec<T>>>,
}

impl<T> LocationMap<T> {
    fn new(body: &Body) -> Self {
        LocationMap {
            map: (body.basic_blocks.iter())
                .map(|block| (0..=block.statements.len()).map(|_| Vec::new()).collect())
                .collect(),
        }
    }
}

impl<T> std::ops::Index<Location> for LocationMap<T> {
    type Output = [T];
    fn index(&self, location: Location) -> &[T] {
        &self.map[location.block.index()][location.statement_index]
    }
}

impl<T> LocationMap<T> {
    fn push(&mut self, location: Location, value: T) {
        self.map[location.block.index()][location.statement_index].push(value);
    }
}

pub struct MoveData {
    pub move_paths: Vec<MovePath>,
    pub moves: Vec<MoveOut>,
    /// The moves at each location.
    pub loc_map: LocationMap<MoveOutIndex>,
    /// The moves out of each path.
    pub path_map: Vec<Vec<MoveOutIndex>>,
    pub rev_lookup: MovePathLookup,
    pub inits: Vec<Init>,
    /// The initializations at each location.
    pub init_loc_map: LocationMap<InitIndex>,
    /// The initializations of each path.
    pub init_path_map: Vec<Vec<InitIndex>>,
}

/// How a move path extends its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MoveSubPath {
    Deref,
    Field(usize),
    ConstantIndex(u64),
    Downcast(VariantId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MoveSubPathResult {
    One(MoveSubPath),
    Subslice {
        from: u64,
        to: u64,
    },
    /// The place has no move path of its own (an index, or from the end).
    Stop,
}

impl MoveSubPath {
    pub fn of(elem: &PlaceElem) -> MoveSubPathResult {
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

#[derive(Clone, Copy, Debug)]
pub enum LookupResult {
    Exact(MovePathIndex),
    /// The place has no move path; the closest ancestor that has one, if
    /// any.
    Parent(Option<MovePathIndex>),
}

/// Finds the move path of a place.
pub struct MovePathLookup {
    locals: Vec<Option<MovePathIndex>>,
    projections: FxHashMap<(MovePathIndex, MoveSubPath), MovePathIndex>,
    un_derefer: UnDerefer,
}

impl MovePathLookup {
    pub fn find(&self, place: &Place) -> LookupResult {
        let Some(mut result) = self.find_local(place.local) else {
            return LookupResult::Parent(None);
        };
        for (_, elem) in self.un_derefer.iter_projections(place) {
            let subpath = match MoveSubPath::of(&elem) {
                MoveSubPathResult::One(kind) => self.projections.get(&(result, kind)),
                // Just use the parent move path.
                MoveSubPathResult::Subslice { .. } | MoveSubPathResult::Stop => None,
            };
            let Some(&subpath) = subpath else {
                return LookupResult::Parent(Some(result));
            };
            result = subpath;
        }
        LookupResult::Exact(result)
    }

    pub fn find_local(&self, local: Local) -> Option<MovePathIndex> {
        self.locals[local.index()]
    }
}

/// For each deref temporary, the places it was copied from (rustc's
/// `UnDerefer`): a place through it is a place through them.
#[derive(Default)]
struct UnDerefer {
    deref_chains: FxHashMap<Local, Vec<Place>>,
}

impl UnDerefer {
    fn insert(&mut self, local: Local, reffed: Place) {
        let mut chain = self.deref_chains.remove(&reffed.local).unwrap_or_default();
        chain.push(reffed);
        self.deref_chains.insert(local, chain);
    }

    fn deref_chain(&self, local: Local) -> &[Place] {
        self.deref_chains.get(&local).map_or(&[], Vec::as_slice)
    }

    /// The projections of `place`, each with the place it projects, seen
    /// through the deref temporaries it starts from.
    fn iter_projections(&self, place: &Place) -> Vec<(Place, PlaceElem)> {
        let chain = self.deref_chain(place.local);
        let last = (!place.projection.is_empty()).then_some(place);
        (chain.iter().chain(last))
            .flat_map(|place| {
                (place.iter_projections()).map(|(prefix, elem)| (prefix, elem.clone()))
            })
            .collect()
    }
}

impl MoveData {
    /// The move data of `body`, with move paths for the places whose types
    /// `filter` keeps.
    pub fn gather_moves(
        cx: &mut bluing_ty::TyCx<'_>,
        body: &Body,
        filter: &mut dyn FnMut(&mut bluing_ty::TyCx<'_>, bluing_ty::ty::Ty) -> bool,
    ) -> MoveData {
        builder::gather_moves(cx, body, filter)
    }

    /// The local `mpi` is in.
    pub fn base_local(&self, mut mpi: MovePathIndex) -> Local {
        loop {
            let path = &self.move_paths[mpi.index()];
            if let Some(local) = path.place.as_local() {
                return local;
            }
            mpi = path.parent.expect("root move paths are locals");
        }
    }

    /// The children of `path`, newest first.
    pub fn children(&self, path: MovePathIndex) -> impl Iterator<Item = MovePathIndex> + '_ {
        std::iter::successors(self.move_paths[path.index()].first_child, |&child| {
            self.move_paths[child.index()].next_sibling
        })
    }

    /// The parents of `path`, nearest first.
    pub fn parents(&self, path: MovePathIndex) -> impl Iterator<Item = MovePathIndex> + '_ {
        std::iter::successors(self.move_paths[path.index()].parent, |&parent| {
            self.move_paths[parent.index()].parent
        })
    }

    /// `root` or the first of its descendants, depth first, that `pred`
    /// holds for (rustc's `find_in_move_path_or_its_descendants`).
    pub fn find_in_move_path_or_its_descendants(
        &self,
        root: MovePathIndex,
        pred: impl Fn(MovePathIndex) -> bool,
    ) -> Option<MovePathIndex> {
        if pred(root) {
            return Some(root);
        }
        let mut todo: Vec<MovePathIndex> = self.move_paths[root.index()]
            .first_child
            .into_iter()
            .collect();
        while let Some(mpi) = todo.pop() {
            if pred(mpi) {
                return Some(mpi);
            }
            let path = &self.move_paths[mpi.index()];
            todo.extend(path.first_child);
            todo.extend(path.next_sibling);
        }
        None
    }
}
