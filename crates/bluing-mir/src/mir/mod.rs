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
mod validate;

use bluing_base::TextRange;
use bluing_hir::body::{BodyOwner, LocalId};
use bluing_hir::lint::LintScopeId;
use bluing_hir::{ConstId, Name, StaticId, VariantId};
use bluing_ty::ty::{AdtId, Const, Mutability, Substs, Ty};

pub use bluing_typeck::{BindingMode, PointerCoercion};
pub use place::{Place, PlaceElem, PlaceTy};
pub use print::print_body;
pub use validate::validate;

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

/// The MIR of a function, constant or static.
#[derive(Clone, Debug)]
pub struct Body {
    pub owner: BodyOwner,
    pub basic_blocks: Vec<BasicBlockData>,
    pub source_scopes: Vec<SourceScopeData>,
    pub local_decls: Vec<LocalDecl>,
    /// How many arguments the body takes: `_1` to `_{arg_count}`.
    pub arg_count: usize,
    /// The variables the code names, in the order they are declared.
    pub var_debug_info: Vec<VarDebugInfo>,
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

/// What a local stands for, for borrow checking and its diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalInfo {
    /// The return place or a temporary.
    Temp,
    /// A variable the code declares: a binding of a pattern, a parameter
    /// or `self`.
    User { var: LocalId, mode: BindingMode },
    /// The reference to a binding that a match guard reads the binding
    /// through, before the arm binds it.
    RefForGuard(Local),
    /// A fake borrow of a place a match tests, read after its guards.
    FakeBorrow,
    /// A temporary holding a reference to a static.
    StaticRef(StaticId),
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
        args: Vec<Operand>,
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

#[derive(Clone, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Constant(Box<Constant>),
}

impl Operand {
    /// The operand read by copy: for an operand used twice, the first use
    /// must not move it.
    pub fn to_copy(&self) -> Operand {
        match self {
            Operand::Move(place) => Operand::Copy(place.clone()),
            other => other.clone(),
        }
    }

    pub fn place(&self) -> Option<&Place> {
        match self {
            Operand::Copy(place) | Operand::Move(place) => Some(place),
            Operand::Constant(_) => None,
        }
    }
}

/// A constant of type `ty`.
#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub ty: Ty,
    pub value: ConstantValue,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ConstantValue {
    /// The bits of a `bool` (0 or 1), `char`, integer (two's complement,
    /// truncated to its width) or float.
    Scalar(u128),
    /// The value of a type without data: a function item, `()`.
    ZeroSized,
    /// A string literal (`&str`).
    Str(String),
    /// A byte string literal (`&[u8; N]`).
    ByteStr(Vec<u8>),
    /// The value of a constant item, for the generic arguments of its impl
    /// or trait; constant evaluation computes it.
    Unevaluated { id: ConstId, substs: Substs },
    /// A constant of the type system: an array length or a const
    /// parameter.
    Ty(Const),
    /// A reference to a static (`&T`, or `*mut T` for a mutable one).
    StaticRef(StaticId),
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    Use(Operand),
    /// `[value; count]`.
    Repeat(Operand, Const),
    Ref(BorrowKind, Place),
    RawPtr(RawPtrKind, Place),
    Cast(CastKind, Operand, Ty),
    BinaryOp(BinOp, Box<(Operand, Operand)>),
    UnaryOp(UnOp, Operand),
    /// The discriminant of the enum in the place, as an `isize`.
    Discriminant(Place),
    Aggregate(Box<AggregateKind>, Vec<Operand>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowKind {
    Shared,
    /// A borrow borrow checking sees but code generation does not: of the
    /// places a `match` tests, while its guards run.
    Fake(FakeBorrowKind),
    Mut {
        kind: MutBorrowKind,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FakeBorrowKind {
    /// Only the place itself (not what it points to) may not change.
    Shallow,
    /// Nothing in the place may change.
    Deep,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutBorrowKind {
    Default,
    /// A two-phase borrow: only activated when the call it is an argument
    /// of happens.
    TwoPhaseBorrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawPtrKind {
    Const,
    Mut,
    /// A pointer taken only to read a slice's length, which borrow
    /// checking treats as a shared borrow.
    FakeForPtrMetadata,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    IntToInt,
    IntToFloat,
    FloatToInt,
    FloatToFloat,
    PtrToPtr,
    FnPtrToPtr,
    /// A pointer to its address.
    PointerExposeProvenance,
    /// An address to a pointer.
    PointerWithExposedProvenance,
    PointerCoercion(PointerCoercion, CoercionSource),
}

/// Whether a pointer coercion was written as an `as` cast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoercionSource {
    AsCast,
    Implicit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    /// `(a + b, overflowed)`, for overflow checks.
    AddWithOverflow,
    Sub,
    SubWithOverflow,
    Mul,
    MulWithOverflow,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Eq,
    Lt,
    Le,
    Ne,
    Ge,
    Gt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    /// The length of a slice from a pointer or reference to it.
    PtrMetadata,
}

#[derive(Clone, Debug)]
pub enum AggregateKind {
    /// An array of this element type.
    Array(Ty),
    Tuple,
    /// A struct, or an enum's variant.
    Adt {
        adt: AdtId,
        variant: Option<VariantId>,
        substs: Substs,
    },
}
