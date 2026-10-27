//! THIR: a body as a tree in which everything type checking decided is
//! explicit, as rustc's THIR. Each automatic dereference, borrow and
//! coercion is an expression of its own; method calls, overloaded
//! operators and overloaded dereferences and indexing are calls of their
//! functions; constructors are aggregates; statics are dereferences of
//! references to them. Each expression of the HIR is wrapped in its region
//! scope (and its destruction scope, when it has one), and knows where its
//! temporaries live.
//!
//! THIR is built only for bodies whose type checking found no errors.

mod build;
pub(crate) mod check_match;
mod print;
pub mod visit;

use bluing_base::TextRange;
use bluing_hir::body::{ArithOp, CmpOp, Literal, LocalId, LogicOp};
use bluing_hir::lint::LintScopeId;
use bluing_hir::{GenericParamId, StaticId, VariantId};
use bluing_ty::ty::{AdtId, Const, Mutability, Substs, Ty};
use bluing_typeck::PointerCoercion;
use la_arena::{Arena, Idx};

pub use bluing_typeck::BindingMode;
pub use build::build_thir;
pub use print::print;

use crate::mir::ConstDef;
use crate::scope::{Scope, ScopeTree};

pub type ExprId = Idx<Expr>;
pub type StmtId = Idx<Stmt>;
pub type BlockId = Idx<Block>;
pub type ArmId = Idx<Arm>;

/// A body's THIR with its root expression, and the region scopes it was
/// built with, which MIR building needs too.
#[derive(Debug)]
pub struct ThirBody {
    pub thir: Thir,
    pub root: ExprId,
    pub scopes: ScopeTree,
}

/// The THIR of one body.
#[derive(Debug, Default)]
pub struct Thir {
    pub exprs: Arena<Expr>,
    pub stmts: Arena<Stmt>,
    pub blocks: Arena<Block>,
    pub arms: Arena<Arm>,
    /// A function's parameters, in order (`self` first).
    pub params: Vec<Param>,
    /// The lint root of the body's owner: the innermost node with lint
    /// level attributes around it.
    pub lint_root: Option<LintScopeId>,
}

/// The lint levels of a part of the body, for MIR's source scopes: those
/// of the innermost node with lint level attributes around it
/// (`Explicit`), or of what is around (`Inherited`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintLevel {
    Inherited,
    Explicit(Option<LintScopeId>),
}

#[derive(Debug)]
pub struct Param {
    pub ty: Ty,
    /// The parameter's pattern; `None` for `self`, which binds
    /// [`Param::self_local`].
    pub pat: Option<Box<Pat>>,
    pub self_local: Option<LocalId>,
    pub lint_level: LintLevel,
}

#[derive(Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub range: TextRange,
    /// Where a temporary holding this expression's value lives: `None`
    /// means to the end of the program (in constants).
    pub temp_lifetime: Option<Scope>,
}

#[derive(Debug)]
pub enum ExprKind {
    /// The value, evaluated in a region scope.
    Scope {
        scope: Scope,
        value: ExprId,
        lint_level: LintLevel,
    },
    If {
        /// The scope of the `then` branch and the condition's temporaries.
        then_scope: Scope,
        condition: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    },
    /// A call of a function value: a function item (`fun` is a
    /// [`ExprKind::ZstLiteral`]), or a function pointer. Method calls and
    /// overloaded operators are calls of their functions too.
    Call {
        fun: ExprId,
        args: Vec<ExprId>,
        /// Whether the code wrote a call (not a method call or operator).
        from_hir_call: bool,
    },
    /// A built-in dereference: of a reference or raw pointer.
    Deref {
        arg: ExprId,
    },
    /// A built-in arithmetic, bitwise or shift operation.
    Binary {
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// A built-in comparison.
    Compare {
        op: CmpOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// `&&` or `||`.
    LogicalOp {
        op: LogicOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Built-in `!` or `-`.
    Unary {
        op: UnaryOp,
        arg: ExprId,
    },
    /// An `as` cast that converts the value; MIR building picks the
    /// conversion from the types.
    Cast {
        source: ExprId,
    },
    /// A value used as it is: an `as` cast that is a coercion, or a
    /// condition whose temporaries are dropped before its branches.
    Use {
        source: ExprId,
    },
    /// A value of type `!` as any type.
    NeverToAny {
        source: ExprId,
    },
    PointerCoercion {
        cast: PointerCoercion,
        source: ExprId,
        /// Whether the code wrote it as an `as` cast.
        is_from_as_cast: bool,
    },
    /// `loop`, or a desugared `while`; `body` is a [`ExprKind::Block`].
    Loop {
        body: ExprId,
    },
    /// `let pat = expr` in a condition.
    Let {
        expr: ExprId,
        pat: Box<Pat>,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<ArmId>,
    },
    Block {
        block: BlockId,
    },
    Assign {
        lhs: ExprId,
        rhs: ExprId,
    },
    /// A built-in compound assignment.
    AssignOp {
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// A field of a struct or tuple.
    Field {
        lhs: ExprId,
        index: usize,
    },
    /// Built-in indexing of an array or slice.
    Index {
        lhs: ExprId,
        index: ExprId,
    },
    VarRef {
        local: LocalId,
    },
    Borrow {
        kind: BorrowKind,
        arg: ExprId,
    },
    RawBorrow {
        mutability: Mutability,
        arg: ExprId,
    },
    /// `break` out of the loop or labeled block whose scope is `label`.
    Break {
        label: Scope,
        value: Option<ExprId>,
    },
    Continue {
        label: Scope,
    },
    Return {
        value: Option<ExprId>,
    },
    Repeat {
        value: ExprId,
        count: Const,
    },
    Array {
        fields: Vec<ExprId>,
    },
    Tuple {
        fields: Vec<ExprId>,
    },
    /// A struct or variant value: a struct literal, a constructor call, or
    /// a unit struct or variant.
    Adt(Box<AdtExpr>),
    Literal {
        lit: Literal,
        /// Whether the literal is negated (`-1` as a whole).
        neg: bool,
    },
    /// A scalar the compiler computed, as bits of the expression's type:
    /// the offset of a unit variant cast to an integer from the written
    /// discriminant it counts from.
    NonHirLiteral {
        bits: u128,
    },
    /// A value of a zero-sized type with nothing to evaluate: a function
    /// item.
    ZstLiteral,
    /// A constant item, with the generic arguments of its impl or trait,
    /// or an enum's written discriminant, with the enum's.
    NamedConst {
        def: ConstDef,
        substs: Substs,
    },
    ConstParam {
        param: GenericParamId,
    },
    /// A reference (`&T`, its lifetime erased as all inside bodies, or
    /// `*mut T` for a mutable static) to a static;
    /// a use of a static is a [`ExprKind::Deref`] of it.
    StaticRef {
        id: StaticId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowKind {
    Shared,
    Mut {
        /// A two-phase borrow (of a method receiver, an operand of an
        /// overloaded compound assignment, or a reborrowed argument), which
        /// is only activated when the call happens.
        two_phase: bool,
    },
}

#[derive(Debug)]
pub struct AdtExpr {
    pub adt: AdtId,
    /// The variant, for an enum.
    pub variant: Option<VariantId>,
    pub substs: Substs,
    pub fields: Vec<FieldExpr>,
    /// The `..base` of a struct literal, with every field's type.
    pub base: Option<FruInfo>,
}

#[derive(Debug)]
pub struct FieldExpr {
    pub index: usize,
    pub expr: ExprId,
}

#[derive(Debug)]
pub struct FruInfo {
    pub base: ExprId,
    pub field_tys: Vec<Ty>,
}

#[derive(Debug)]
pub struct Block {
    pub scope: Scope,
    pub stmts: Vec<StmtId>,
    pub expr: Option<ExprId>,
    /// Whether `break` can leave it (a labeled block).
    pub targeted_by_break: bool,
    pub is_unsafe: bool,
    pub range: TextRange,
}

#[derive(Debug)]
pub enum Stmt {
    Expr {
        scope: Scope,
        expr: ExprId,
    },
    Let {
        /// The rest of the block, where the bindings live.
        remainder_scope: Scope,
        /// The statement itself, where its temporaries die.
        init_scope: Scope,
        pattern: Box<Pat>,
        initializer: Option<ExprId>,
        else_block: Option<BlockId>,
        lint_level: LintLevel,
        /// Whether lowering made it from a destructuring assignment, whose
        /// variables have no names for debugging.
        from_assignment: bool,
        range: TextRange,
    },
}

#[derive(Debug)]
pub struct Arm {
    pub pattern: Box<Pat>,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub scope: Scope,
    pub lint_level: LintLevel,
    pub range: TextRange,
}

#[derive(Debug)]
pub struct Pat {
    pub ty: Ty,
    pub range: TextRange,
    pub kind: PatKind,
}

#[derive(Debug)]
pub enum PatKind {
    Wild,
    Binding {
        local: LocalId,
        /// The variable's type: the matched value's, or a reference to it.
        var_ty: Ty,
        mode: BindingMode,
        /// Whether the binding is `mut` (by value).
        mutable: bool,
        subpattern: Option<Box<Pat>>,
        /// Whether this is the first of an or-pattern's bindings of the
        /// local.
        is_primary: bool,
        /// The innermost node with lint level attributes around it.
        lint_root: Option<LintScopeId>,
    },
    /// An enum variant with its fields.
    Variant {
        variant: VariantId,
        substs: Substs,
        subpatterns: Vec<FieldPat>,
    },
    /// A struct or tuple with its fields.
    Leaf {
        subpatterns: Vec<FieldPat>,
    },
    /// A reference pattern, or a reference a default binding mode
    /// dereferences.
    Deref {
        subpattern: Box<Pat>,
    },
    Constant {
        value: ConstValue,
    },
    Range {
        lo: Option<ConstValue>,
        hi: Option<ConstValue>,
        inclusive: bool,
    },
    /// A slice pattern on a slice.
    Slice {
        prefix: Vec<Pat>,
        slice: Option<Box<Pat>>,
        suffix: Vec<Pat>,
    },
    /// A slice pattern on an array.
    Array {
        prefix: Vec<Pat>,
        slice: Option<Box<Pat>>,
        suffix: Vec<Pat>,
    },
    Or {
        pats: Vec<Pat>,
    },
    /// A pattern whose lowering reported an error; `check_match` then
    /// fails, so MIR is not built.
    Error,
}

#[derive(Debug)]
pub struct FieldPat {
    pub field: usize,
    pub pattern: Pat,
}

/// The value of a constant in a pattern.
#[derive(Clone, Debug, PartialEq)]
pub enum ConstValue {
    Bool(bool),
    Char(char),
    /// An integer, as its two's-complement bits.
    Int(u128),
    /// A float, as the digits of its literal with a `-` if it is negated
    /// (rounded later to its type).
    Float(String),
    Str(String),
    ByteStr(Vec<u8>),
}
