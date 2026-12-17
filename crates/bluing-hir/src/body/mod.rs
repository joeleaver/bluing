//! Function bodies and constant initializers, lowered to body HIR with every
//! name resolved.
//!
//! Lowering resolves local variables and loop labels as it goes, since only
//! it knows the block structure. Paths to items are resolved afterwards, with
//! the same machinery as signatures: a local variable can only shadow a path
//! made of a single name, and lowering checks that case itself.

mod anon;
mod assign;
mod cond;
mod control;
mod expr;
mod literal;
mod lower;
mod pat;
mod pat_list;
mod resolve;
mod walk;

pub(crate) use anon::OuterLocals;
pub use anon::{AnonConst, AnonConstKind, AnonConsts};
pub use literal::{FloatSuffix, IntSuffix, Literal, LiteralError, lower_literal};

use std::collections::BTreeMap;

use bluing_base::{Diagnostic, FileId, TextRange};
use la_arena::{Arena, ArenaMap, Idx};

use crate::hir::{ConstExprPtr, GenericArgs, Path, TypeRef};
use crate::resolve::{LifetimeRes, PathRes};
use crate::{AnonConstId, ConstId, CrateGraph, FnId, Hir, Name, Resolutions, StaticId};

/// The item a body belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BodyOwner {
    Fn(FnId),
    Const(ConstId),
    Static(StaticId),
    AnonConst(AnonConstId),
}

pub type ExprId = Idx<Expr>;
pub type PatId = Idx<Pat>;
pub type LocalId = Idx<Local>;

/// A loop or labeled block that `break` can target (and, for loops,
/// `continue`). Indexes [`Body::break_targets`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BreakTarget(pub u32);

#[derive(Debug)]
pub struct Body {
    pub owner: BodyOwner,
    pub file: FileId,
    pub exprs: Arena<Expr>,
    pub expr_ranges: ArenaMap<ExprId, TextRange>,
    pub pats: Arena<Pat>,
    pub pat_ranges: ArenaMap<PatId, TextRange>,
    pub locals: Arena<Local>,
    /// The parameter patterns of a function, in order, after `self`.
    pub params: Vec<PatId>,
    /// The `self` parameter of a method.
    pub self_local: Option<LocalId>,
    /// The loop or block expression of each break target.
    pub break_targets: Vec<ExprId>,
    /// The function's block, or the constant's initializer (for a constant
    /// argument written as a type, its path).
    pub root: ExprId,
    /// Resolutions of the paths and lifetimes written inside the body. Their
    /// ids count separately from the ids of paths in signatures.
    pub paths: Vec<Option<PathRes>>,
    pub lifetimes: Vec<Option<LifetimeRes>>,
}

impl Body {
    /// The resolution of a path written in this body.
    pub fn path_res(&self, path: &Path) -> Option<PathRes> {
        self.paths.get(path.id.0 as usize).copied().flatten()
    }
}

/// A local variable: a binding in a pattern, or `self`.
#[derive(Debug)]
pub struct Local {
    pub name: Name,
    pub mutable: bool,
    pub range: TextRange,
}

#[derive(Debug)]
pub enum Expr {
    /// An expression that could not be lowered; a diagnostic was reported.
    Missing,
    Literal(Literal),
    Path(PathExpr),
    Block(Block),
    /// The condition may contain [`Expr::Let`]s joined by `&&` (a let
    /// chain); their bindings are in scope in later conditions and in
    /// `then_branch`.
    If {
        condition: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    },
    /// `let pat = scrutinee` as a condition of `if`, `while` or a match
    /// guard, alone or in a `&&` chain. Lowering allows it nowhere else.
    Let {
        pat: PatId,
        scrutinee: ExprId,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
    },
    /// `loop`, or a `while` loop desugared as rustc does:
    /// `loop { if condition { body } else { break } }`.
    Loop {
        body: ExprId,
        target: BreakTarget,
        source: LoopSource,
    },
    Break {
        target: BreakTarget,
        value: Option<ExprId>,
    },
    Continue {
        target: BreakTarget,
    },
    Return(Option<ExprId>),
    Call {
        callee: ExprId,
        args: Vec<ExprId>,
    },
    MethodCall {
        receiver: ExprId,
        method: Name,
        method_range: TextRange,
        generic_args: Option<GenericArgs>,
        args: Vec<ExprId>,
    },
    /// Named or tuple-index (`0`, `1`, ...) field access.
    Field {
        base: ExprId,
        name: Name,
        name_range: TextRange,
    },
    /// `Path { field: value, ..base }`
    Struct {
        path: Path,
        fields: Vec<FieldInit>,
        base: Option<ExprId>,
    },
    Tuple(Vec<ExprId>),
    Array(Vec<ExprId>),
    /// `[value; count]`, where `count` is an anonymous constant.
    Repeat {
        value: ExprId,
        count: ConstExprPtr,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    Ref {
        mutable: bool,
        expr: ExprId,
    },
    /// `expr as ty`.
    Cast {
        expr: ExprId,
        ty: TypeRef,
    },
    Unary {
        op: UnaryOp,
        expr: ExprId,
    },
    Binary {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Assign {
        lhs: ExprId,
        rhs: ExprId,
    },
    /// `lhs op= rhs`
    CompoundAssign {
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
    },
}

/// What a [`Expr::Loop`] was written as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopSource {
    Loop,
    While,
}

#[derive(Debug)]
pub enum PathExpr {
    Local(LocalId),
    /// A path to an item; its resolution is in [`Body::paths`].
    Item(Path),
}

#[derive(Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<ExprId>,
    /// Set for a labeled block, which `break` can target.
    pub target: Option<BreakTarget>,
    pub is_unsafe: bool,
}

#[derive(Debug)]
pub enum Stmt {
    Let {
        pat: PatId,
        ty: Option<TypeRef>,
        init: Option<ExprId>,
        /// The block of `let ... else`, which must diverge. The pattern's
        /// bindings are not in scope in it.
        else_branch: Option<ExprId>,
        /// Whether lowering made this `let` from a destructuring assignment
        /// (`(a, b) = (b, a)` is `{ let (lhs, lhs) = (b, a); a = lhs; b = lhs; }`
        /// with a fresh local for each `lhs`, as in rustc).
        from_assignment: bool,
        /// The statement with its attributes (or the assignment).
        range: TextRange,
    },
    Expr {
        expr: ExprId,
        has_semi: bool,
    },
}

#[derive(Debug)]
pub struct FieldInit {
    pub name: Name,
    pub range: TextRange,
    pub value: ExprId,
}

#[derive(Debug)]
pub struct MatchArm {
    pub pat: PatId,
    /// The guard's condition, which may be a let chain whose bindings are in
    /// scope in `body`.
    pub guard: Option<ExprId>,
    pub body: ExprId,
    /// The arm with its attributes.
    pub range: TextRange,
}

#[derive(Debug)]
pub enum Pat {
    /// A pattern that could not be lowered; a diagnostic was reported.
    Missing,
    Wild,
    /// `x`, `mut x`, `ref x`, `ref mut x`, optionally with `@ subpattern`.
    Bind {
        local: LocalId,
        annotation: BindingAnnotation,
        subpat: Option<PatId>,
    },
    /// `(a, b, ..)`
    Tuple {
        elements: Vec<PatId>,
        /// Where `..` is among the elements, if present.
        rest: Option<usize>,
    },
    /// `Path(a, b, ..)`: a tuple struct or tuple variant.
    TupleStruct {
        path: Path,
        elements: Vec<PatId>,
        rest: Option<usize>,
    },
    /// `Path { field: pat, .. }`
    Struct {
        path: Path,
        fields: Vec<FieldPat>,
        has_rest: bool,
    },
    /// A unit struct, unit variant or constant: an [`Expr::Path`] to an
    /// item. A lone name that resolves to one of those is lowered to this.
    Path(ExprId),
    /// A literal, possibly negated: an [`Expr::Literal`], or an
    /// [`Expr::Unary`] negating one.
    Lit(ExprId),
    /// `start..=end`, `start..end`, `start..`, `..=end` or `..end`. Each
    /// bound is a literal or path expression, as in [`Pat::Lit`] and
    /// [`Pat::Path`].
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    /// `&pat` or `&mut pat`
    Ref {
        mutable: bool,
        pat: PatId,
    },
    /// `[a, b, rest @ .., z]`
    Slice {
        prefix: Vec<PatId>,
        /// The `..`: [`Pat::Wild`], or a binding for `name @ ..`.
        rest: Option<PatId>,
        suffix: Vec<PatId>,
    },
    /// `a | b`. Every alternative binds the same names, to the same locals.
    Or(Vec<PatId>),
}

/// How a binding was written: `ref` and `mut` (in `ref mut x`, `mut`
/// belongs to the reference).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingAnnotation {
    pub by_ref: bool,
    pub mutable: bool,
}

#[derive(Debug)]
pub struct FieldPat {
    pub name: Name,
    pub range: TextRange,
    pub pat: PatId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Deref,
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Arith(ArithOp),
    /// `&&` and `||`, which short-circuit.
    Logic(LogicOp),
    Cmp(CmpOp),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogicOp {
    And,
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Lowers and resolves every body in the compilation, and the anonymous
/// constants in signatures (`anon_consts`, found resolving them) and in
/// bodies.
pub(crate) fn lower_bodies(
    hir: &Hir,
    graph: &CrateGraph,
    resolutions: &Resolutions,
    files: &crate::Files,
    anon_consts: Vec<crate::resolve::AnonConstSource>,
) -> (BTreeMap<BodyOwner, Body>, AnonConsts, Vec<Diagnostic>) {
    let mut bodies = BTreeMap::new();
    let mut diagnostics = Vec::new();
    let env = crate::resolve::NameEnv::finished(hir, graph, resolutions);
    let mut pending = anon_consts;
    let mut outer_locals = anon::OuterLocals::new();
    for (owner, file, node) in lower::body_sources(hir, files) {
        let scope = lower::owner_scope(hir, owner, file);
        let mut body = lower::lower(
            &env,
            owner,
            file,
            scope.clone(),
            &node,
            files.get(file).origin.is_some(),
            Vec::new(),
            &mut outer_locals,
            &mut diagnostics,
        );
        let found = resolve::resolve_paths(
            hir,
            graph,
            resolutions,
            &scope,
            &mut body,
            &outer_locals,
            &mut diagnostics,
        );
        pending.extend(found);
        bodies.insert(owner, body);
    }
    let mut anon = AnonConsts::default();
    let cx = anon::AnonCx {
        hir,
        graph,
        resolutions,
        files,
        env: &env,
    };
    anon::lower_anon_consts(
        &cx,
        pending,
        &outer_locals,
        &mut anon,
        &mut bodies,
        &mut diagnostics,
    );
    (bodies, anon, diagnostics)
}
