//! What each point of a body does to the initialization of move paths,
//! as rustc's `drop_flag_effects.rs`: a move or a drop makes a path and
//! everything under it absent, an initialization present, and the
//! arguments are present on entry. And which variants a `switchInt` on
//! an enum's discriminant rules out on each edge.

use bluing_hir::VariantId;
use bluing_ty::layout::POINTER_BITS;
use bluing_ty::ty::{AdtId, TyKind};
use bluing_ty::{ConstEval, TyCx};
use rustc_hash::FxHashMap;

use super::Idx;
use super::move_paths::{InitKind, LookupResult, MoveData, MovePathIndex};
use crate::mir::{
    BasicBlock, Body, Local, Location, Operand, Place, PlaceElem, Rvalue, StatementKind,
    TerminatorKind,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropFlagState {
    /// Initialized.
    Present,
    /// Moved out of, or never initialized.
    Absent,
}

/// The child of `path` whose last projection satisfies `cond`.
pub fn move_path_children_matching(
    data: &MoveData,
    path: MovePathIndex,
    cond: impl Fn(&PlaceElem) -> bool,
) -> Option<MovePathIndex> {
    data.children(path)
        .find(|&child| (data.move_paths[child.index()].place.projection.last()).is_some_and(&cond))
}

/// Calls `f` with each path under what `lookup` found, if it found a
/// path of the place itself.
pub fn on_lookup_result_bits(
    data: &MoveData,
    lookup: LookupResult,
    f: &mut impl FnMut(MovePathIndex),
) {
    if let LookupResult::Exact(path) = lookup {
        on_all_children_bits(data, path, f);
    }
}

/// Calls `f` with `path` and each path under it, depth first.
pub fn on_all_children_bits(
    data: &MoveData,
    path: MovePathIndex,
    f: &mut impl FnMut(MovePathIndex),
) {
    f(path);
    let mut next = data.move_paths[path.index()].first_child;
    while let Some(child) = next {
        on_all_children_bits(data, child, f);
        next = data.move_paths[child.index()].next_sibling;
    }
}

/// Calls `f` with each move path of the arguments, initialized on entry.
pub fn drop_flag_effects_for_function_entry(
    body: &Body,
    data: &MoveData,
    f: &mut impl FnMut(MovePathIndex, DropFlagState),
) {
    for arg in 1..=body.arg_count {
        let lookup = data.rev_lookup.find(&Place::local(Local::new(arg)));
        on_lookup_result_bits(data, lookup, &mut |path| f(path, DropFlagState::Present));
    }
}

/// Calls `f` with what `location` does to each move path.
pub fn drop_flag_effects_for_location(
    body: &Body,
    data: &MoveData,
    location: Location,
    f: &mut impl FnMut(MovePathIndex, DropFlagState),
) {
    for &move_out in &data.loc_map[location] {
        let path = data.moves[move_out.index()].path;
        on_all_children_bits(data, path, &mut |child| f(child, DropFlagState::Absent));
    }
    // A drop moves out of what it drops.
    let block = body.block(location.block);
    if location.statement_index == block.statements.len()
        && let TerminatorKind::Drop { place, .. } = &block.terminator().kind
        && let LookupResult::Exact(path) = data.rev_lookup.find(place)
    {
        on_all_children_bits(data, path, &mut |child| f(child, DropFlagState::Absent));
    }
    for &init in &data.init_loc_map[location] {
        let init = data.inits[init.index()];
        match init.kind {
            InitKind::Deep => on_all_children_bits(data, init.path, &mut |child| {
                f(child, DropFlagState::Present)
            }),
            // A call's result counts where the call returns.
            InitKind::NonPanicPathOnly => {}
        }
    }
}

/// The enum a `switchInt` matches on and the variant each of its values
/// is (rustc's `MaybePlacesSwitchIntData`).
#[derive(Clone, Debug)]
pub struct EnumSwitch {
    pub enum_place: Place,
    pub variants: Vec<VariantId>,
}

/// The `switchInt`s of a body that match on an enum's discriminant, by
/// block: those whose block's last statement reads the discriminant they
/// switch on. Computed once, as finding a variant's discriminant may
/// evaluate constants.
#[derive(Default)]
pub struct EnumSwitches {
    switches: FxHashMap<BasicBlock, EnumSwitch>,
}

impl EnumSwitches {
    pub fn compute(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, body: &Body) -> EnumSwitches {
        let mut switches = FxHashMap::default();
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let TerminatorKind::SwitchInt { discr, targets } = &block.terminator().kind else {
                continue;
            };
            let Some(discr) = discr_place(discr) else {
                continue;
            };
            let Some(last) = block.statements.last() else {
                continue;
            };
            let StatementKind::Assign(lhs, Rvalue::Discriminant(enum_place)) = &last.kind else {
                continue;
            };
            if lhs != discr {
                continue;
            }
            let ty = enum_place.ty(&body.local_decls, &mut cx.interner).ty;
            let TyKind::Adt(AdtId::Enum(id), _) = *cx.interner.kind(ty) else {
                unreachable!("the discriminant of an enum");
            };
            let all = cx.hir.enums[id].variants.clone();
            let discriminants = cx.discriminants(consts, id);
            let mut next = 0;
            let mut variants = Vec::new();
            for &(value, _) in &targets.values {
                // The values are in the order of the variants.
                loop {
                    if discriminants[next] as u128 & mask(POINTER_BITS) == value {
                        variants.push(all[next]);
                        break;
                    }
                    next += 1;
                }
            }
            let switch = EnumSwitch {
                enum_place: enum_place.clone(),
                variants,
            };
            switches.insert(BasicBlock::new(index), switch);
        }
        EnumSwitches { switches }
    }

    pub fn get(&self, block: BasicBlock) -> Option<&EnumSwitch> {
        self.switches.get(&block)
    }
}

fn discr_place(discr: &Operand) -> Option<&Place> {
    match discr {
        Operand::Copy(place) | Operand::Move(place) => Some(place),
        Operand::Constant(_) => None,
    }
}

fn mask(bits: u32) -> u128 {
    if bits == 128 {
        u128::MAX
    } else {
        (1 << bits) - 1
    }
}

/// The variants an edge of an enum's `switchInt` rules out.
pub enum InactiveVariants<'v> {
    /// All but this one (a value's edge).
    Active(VariantId),
    /// These (the otherwise edge).
    Inactives(&'v [VariantId]),
}

impl InactiveVariants<'_> {
    fn contains(&self, variant: VariantId) -> bool {
        match self {
            InactiveVariants::Active(active) => variant != *active,
            InactiveVariants::Inactives(inactives) => inactives.contains(&variant),
        }
    }
}

/// Calls `f` with each path under the variants of `enum_place` that
/// `inactive` rules out.
pub fn on_all_inactive_variants(
    data: &MoveData,
    enum_place: &Place,
    inactive: &InactiveVariants<'_>,
    f: &mut impl FnMut(MovePathIndex),
) {
    let LookupResult::Exact(enum_path) = data.rev_lookup.find(enum_place) else {
        return;
    };
    for variant_path in data.children(enum_path).collect::<Vec<_>>() {
        let place = &data.move_paths[variant_path.index()].place;
        let Some(&PlaceElem::Downcast(variant)) = place.projection.last() else {
            unreachable!("an enum's move paths are its variants");
        };
        if inactive.contains(variant) {
            on_all_children_bits(data, variant_path, f);
        }
    }
}
