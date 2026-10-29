//! MIR: a body as a control-flow graph of basic blocks, each a list of
//! statements ending in a terminator, over numbered locals, as rustc's MIR
//! right after building ("built" MIR). Borrow checking (milestone 5),
//! constant evaluation and code generation work on it.
//!
//! As in rustc, MIR keeps the paths that unwinding from a panic would take
//! (cleanup blocks that drop what is live and resume unwinding), although
//! Bluing's panics abort: borrow checking considers them, so values a
//! cleanup path drops are live where a panic could start. Code generation
//! leaves them out.

mod cfg;
mod place;
mod print;
mod rvalue;
mod validate;
pub mod visit;

use bluing_base::TextRange;
use bluing_hir::body::{BodyOwner, LocalId};
use bluing_hir::lint::LintScopeId;
use bluing_hir::{GenericOwner, Name, StaticId};
use bluing_ty::ty::{CallableId, Mutability, Ty};

pub use bluing_typeck::BindingMode;
pub use cfg::BodyGraph;
pub use place::{Place, PlaceElem, PlaceTy};
pub use print::print_body;
pub use rvalue::*;
pub use validate::validate;

/// Checks that `body` is valid; one that is not is a bug in building it or
/// a pass on it.
pub fn assert_valid(
    cx: &mut bluing_ty::TyCx<'_>,
    consts: &mut dyn bluing_ty::ConstEval,
    env: &mut bluing_typeck::BodyEnv,
    body: &Body,
) {
    let problems = validate(body, cx, consts, env);
    assert!(
        problems.is_empty(),
        "the MIR of {:?} ({:?}) is invalid: {problems:#?}\n{}",
        body.owner,
        body.promoted,
        print_body(body, cx, Some(env.generics()))
    );
}

/// A local: the return place (`_0`), then the arguments, then variables
/// and temporaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Local(pub u32);

impl Local {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

pub const RETURN_PLACE: Local = Local(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BasicBlock(pub u32);

impl BasicBlock {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

pub const START_BLOCK: BasicBlock = BasicBlock(0);

/// A statement of a block (`statement_index` its index), or its
/// terminator (the index past its statements).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Location {
    pub block: BasicBlock,
    pub statement_index: usize,
}

/// A constant promoted out of a body: the index of its own body among the
/// body's promoted ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Promoted(pub u32);

impl Promoted {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A source scope: a part of the body with its own lint levels, or where
/// some variables are visible, nested in its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceScope(pub u32);

impl SourceScope {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The body's own scope, which every other is in.
pub const OUTERMOST_SOURCE_SCOPE: SourceScope = SourceScope(0);

#[derive(Clone, Debug)]
pub struct SourceScopeData {
    pub range: TextRange,
    pub parent: Option<SourceScope>,
    /// The innermost node with lint level attributes around the scope,
    /// whose levels the scope's lints take ([`LintScopes::scope_at`]).
    ///
    /// [`LintScopes::scope_at`]: bluing_hir::lint::LintScopes::scope_at
    pub lint_root: Option<LintScopeId>,
}

/// Where a statement, terminator or local comes from, and the source
/// scope it is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceInfo {
    pub range: TextRange,
    pub scope: SourceScope,
}

impl SourceInfo {
    /// `range` in the body's own scope.
    pub fn outermost(range: TextRange) -> SourceInfo {
        SourceInfo {
            range,
            scope: OUTERMOST_SOURCE_SCOPE,
        }
    }
}

/// What a body's MIR is of (rustc's `MirSource`'s definition): code
/// written in a function, constant or static, or a constructor, whose MIR
/// the compiler makes (`mono::shim`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MirOwner {
    Body(BodyOwner),
    /// A struct's or variant's constructor called as a function.
    Ctor(CallableId),
}

impl MirOwner {
    /// The owner of the HIR body the MIR is built from.
    pub fn body(self) -> BodyOwner {
        match self {
            MirOwner::Body(owner) => owner,
            MirOwner::Ctor(_) => unreachable!("a constructor's MIR is built from no body"),
        }
    }

    /// The environment the MIR's types are in: its body's, or a
    /// constructor's type's.
    pub fn env(self, cx: &mut bluing_ty::TyCx<'_>) -> bluing_typeck::BodyEnv {
        let hir = cx.hir;
        let (generic_owner, module) = match self {
            MirOwner::Body(owner) => return bluing_typeck::BodyEnv::new(cx, owner),
            MirOwner::Ctor(CallableId::StructCtor(id)) => {
                (GenericOwner::Struct(id), hir.structs[id].module)
            }
            MirOwner::Ctor(CallableId::VariantCtor(id)) => {
                let parent = hir.variants[id].parent;
                (GenericOwner::Enum(parent), hir.enums[parent].module)
            }
            MirOwner::Ctor(CallableId::Fn(_)) => unreachable!("a function is no constructor"),
        };
        bluing_typeck::BodyEnv::for_item(cx, generic_owner, module)
    }
}

/// The MIR of a function, constant or static, of a constant promoted out
/// of one, or of a constructor.
#[derive(Clone, Debug)]
pub struct Body {
    pub owner: MirOwner,
    /// Which of `owner`'s promoted constants the body is, if it is one.
    pub promoted: Option<Promoted>,
    pub basic_blocks: Vec<BasicBlockData>,
    pub source_scopes: Vec<SourceScopeData>,
    pub local_decls: Vec<LocalDecl>,
    /// How many arguments the body takes: `_1` to `_{arg_count}`.
    pub arg_count: usize,
    /// The variables the code names, in the order they are declared.
    pub var_debug_info: Vec<VarDebugInfo>,
    /// The constants whose evaluation may fail that the body uses (also
    /// those promotion moved out of it), as rustc's `required_consts`:
    /// evaluated before the body runs, so a failure cannot go unseen.
    pub required_consts: Vec<Constant>,
    /// Which passes have made it what it is (rustc's `MirPhase`).
    pub phase: MirPhase,
}

/// What a body's MIR is: as built and analyzed (borrow checked), or
/// lowered for running, where types relate only by equality (rustc's
/// `MirPhase::Runtime`; `Subtyper` makes subtyping explicit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MirPhase {
    Analysis,
    Runtime,
}

/// A variable's name and the local that holds it (or, in a match guard,
/// the reference to it), and the scope where it is visible.
#[derive(Clone, Debug)]
pub struct VarDebugInfo {
    pub name: Name,
    pub source_info: SourceInfo,
    pub local: Local,
}

impl Body {
    pub fn block(&self, block: BasicBlock) -> &BasicBlockData {
        &self.basic_blocks[block.index()]
    }

    pub fn local(&self, local: Local) -> &LocalDecl {
        &self.local_decls[local.index()]
    }

    pub fn return_ty(&self) -> Ty {
        self.local_decls[RETURN_PLACE.index()].ty
    }

    /// Where the statement or terminator at `location` is.
    pub fn source_info(&self, location: Location) -> &SourceInfo {
        let block = self.block(location.block);
        match block.statements.get(location.statement_index) {
            Some(statement) => &statement.source_info,
            None => &block.terminator().source_info,
        }
    }
}

#[derive(Clone, Debug)]
pub struct LocalDecl {
    /// Whether the local may be assigned after it is initialized: a `mut`
    /// binding, or a temporary.
    pub mutability: Mutability,
    pub ty: Ty,
    pub source_info: SourceInfo,
    pub info: LocalInfo,
}

/// How a user variable is bound (rustc's `BindingForm`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindingForm {
    /// By a pattern. `opt_match_place` is what the pattern matched and
    /// where (rustc's `VarBindingForm::opt_match_place`): the scrutinee,
    /// if it is a place, and its range, for a binding of a `match` arm,
    /// `let` or parameter pattern. Borrow checking groups moves out of it.
    Var {
        opt_match_place: Option<(Option<Place>, TextRange)>,
    },
    /// The `self` parameter, written without a type.
    ImplicitSelf(ImplicitSelfKind),
}

/// How an implicit `self` parameter is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplicitSelfKind {
    /// `self`
    Imm,
    /// `mut self`
    Mut,
    /// `&self`
    RefImm,
    /// `&mut self`
    RefMut,
}

/// What a local stands for, for borrow checking and its diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalInfo {
    /// The return place or a temporary.
    Temp,
    /// A variable the code declares: a binding of a pattern, a parameter
    /// or `self`.
    User {
        var: LocalId,
        mode: BindingMode,
        form: BindingForm,
    },
    /// The reference to a binding that a match guard reads the binding
    /// through, before the arm binds it.
    RefForGuard(Local),
    /// A fake borrow of a place a match tests, read after its guards.
    FakeBorrow,
    /// A temporary holding a reference to a static.
    StaticRef(StaticId),
    /// A temporary holding a pointer a place in the middle of another
    /// dereferences, which `Derefer` takes out of the place (rustc's
    /// `DerefTemp`, until `EraseDerefTemps`).
    DerefTemp,
}

#[derive(Clone, Debug, Default)]
pub struct BasicBlockData {
    pub statements: Vec<Statement>,
    /// Set once the block is finished; every block of a built body has one.
    pub terminator: Option<Terminator>,
    /// Whether the block is on a path unwinding from a panic.
    pub is_cleanup: bool,
}

impl BasicBlockData {
    pub fn terminator(&self) -> &Terminator {
        self.terminator
            .as_ref()
            .expect("every block of a built body is terminated")
    }
}

#[derive(Clone, Debug)]
pub struct Statement {
    pub source_info: SourceInfo,
    pub kind: StatementKind,
}

#[derive(Clone, Debug)]
pub enum StatementKind {
    Assign(Place, Rvalue),
    /// A read that borrow checking sees and code generation ignores.
    FakeRead(FakeReadCause, Place),
    /// The local's storage starts being in use.
    StorageLive(Local),
    StorageDead(Local),
    /// The place is evaluated (its indexes and dereferences checked by
    /// borrow checking) without being read: a `match` scrutinee.
    PlaceMention(Place),
    /// Nothing: what a pass removed, until the graph is simplified.
    Nop,
}

/// Why a [`StatementKind::FakeRead`] is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FakeReadCause {
    /// A place a `match` tests may not change in a guard.
    ForMatchGuard,
    /// The scrutinee of a `match` on a type without values is read.
    ForMatchedPlace,
    /// The place a guard's binding refers to may not change in the guard.
    ForGuardBinding,
    /// A `let` binding is read, so a borrow it holds lives as long.
    ForLet,
    /// The places an index expression's bounds check depends on may not
    /// change while its index is evaluated.
    ForIndex,
}

#[derive(Clone, Debug)]
pub struct Terminator {
    pub source_info: SourceInfo,
    pub kind: TerminatorKind,
}

#[derive(Clone, Debug)]
pub enum TerminatorKind {
    Goto {
        target: BasicBlock,
    },
    /// Branches on the value of an integer, `bool` or `char`.
    SwitchInt {
        discr: Operand,
        targets: SwitchTargets,
    },
    /// Continues unwinding to the caller.
    UnwindResume,
    Return,
    Unreachable,
    /// Runs the destructor of the value in `place`, if it is initialized.
    Drop {
        place: Place,
        target: BasicBlock,
        unwind: UnwindAction,
        /// Whether the drop is of the old value of a place being assigned,
        /// which borrow checking treats as a write.
        replace: bool,
    },
    Call {
        func: Operand,
        args: Vec<Spanned<Operand>>,
        destination: Place,
        /// Where to go when the call returns; `None` when it cannot (its
        /// return type has no values).
        target: Option<BasicBlock>,
        unwind: UnwindAction,
        source: CallSource,
    },
    /// Panics with `msg` unless `cond` is `expected`.
    Assert {
        cond: Operand,
        expected: bool,
        msg: Box<AssertKind>,
        target: BasicBlock,
        unwind: UnwindAction,
    },
    /// Goes to `real_target`; `imaginary_target` is an edge borrow checking
    /// sees, so it cannot use what earlier `match` arms' tests found.
    FalseEdge {
        real_target: BasicBlock,
        imaginary_target: BasicBlock,
    },
    /// Goes to `real_target`, with an unwind edge borrow checking sees: a
    /// loop could run forever without a call.
    FalseUnwind {
        real_target: BasicBlock,
        unwind: UnwindAction,
    },
}

/// A value with the range of the code it is for: a call's argument with
/// its expression's, where borrow checking reports it (rustc's
/// `Spanned<Operand>`).
#[derive(Clone, Debug)]
pub struct Spanned<T> {
    pub node: T,
    pub range: TextRange,
}

/// The values a [`TerminatorKind::SwitchInt`] branches on, as bits, and
/// where every other value goes.
#[derive(Clone, Debug)]
pub struct SwitchTargets {
    pub values: Vec<(u128, BasicBlock)>,
    pub otherwise: BasicBlock,
}

impl SwitchTargets {
    /// Branches on a `bool`: to `else_` when it is false (0), and to
    /// `then` otherwise.
    pub fn if_(then: BasicBlock, else_: BasicBlock) -> SwitchTargets {
        SwitchTargets {
            values: vec![(0, else_)],
            otherwise: then,
        }
    }
}

/// What happens when a terminator panics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnwindAction {
    /// Unwinding continues to the caller.
    Continue,
    /// The terminator cannot panic.
    Unreachable,
    /// The program aborts (a destructor panicking during unwinding).
    Terminate,
    /// Unwinding continues at this cleanup block.
    Cleanup(BasicBlock),
}

/// Where a call came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallSource {
    /// A call the code wrote, or a method call.
    Normal,
    /// The call of an operator's or an overloaded dereference's method.
    OverloadedOperator,
    /// The comparison of a string with a constant in a pattern.
    MatchCmp,
}

/// Why an [`TerminatorKind::Assert`] panics.
#[derive(Clone, Debug)]
pub enum AssertKind {
    BoundsCheck { len: Operand, index: Operand },
    Overflow(BinOp, Operand, Operand),
    OverflowNeg(Operand),
    DivisionByZero(Operand),
    RemainderByZero(Operand),
}
