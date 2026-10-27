//! Operands and rvalues: what statements compute, from constants and the
//! values in places.

use bluing_hir::body::BodyOwner;
use bluing_hir::{AnonConstId, ConstId, StaticId, VariantId};
use bluing_ty::ty::{AdtId, Const, Interner, Substs, Ty};

pub use bluing_typeck::PointerCoercion;

use super::{LocalDecl, Place, Promoted};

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

    pub fn ty(&self, local_decls: &[LocalDecl], interner: &mut Interner) -> Ty {
        match self {
            Operand::Copy(place) | Operand::Move(place) => place.ty(local_decls, interner).ty,
            Operand::Constant(constant) => constant.ty,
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
    /// or trait, or of an anonymous constant (an enum discriminant's, for
    /// the enum's); constant evaluation computes it.
    Unevaluated { def: ConstDef, substs: Substs },
    /// A constant of the type system: an array length or a const
    /// parameter.
    Ty(Const),
    /// A reference to a static (`&T`, or `*mut T` for a mutable one).
    StaticRef(StaticId),
    /// A reference to a constant promoted out of the body (`owner`'s, with
    /// the body's own generic arguments as `substs`): `&5` that lives as
    /// long as the program.
    Promoted {
        owner: BodyOwner,
        index: Promoted,
        substs: Substs,
    },
}

/// What an unevaluated constant is the value of (rustc's
/// `UnevaluatedConst::def`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstDef {
    Item(ConstId),
    Anon(AnonConstId),
}

impl ConstDef {
    /// The body whose value it is.
    pub fn owner(self) -> BodyOwner {
        match self {
            ConstDef::Item(id) => BodyOwner::Const(id),
            ConstDef::Anon(id) => BodyOwner::AnonConst(id),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    /// The operand's value; a reference in it is retagged (for the
    /// aliasing model), unless `WithRetag::No`.
    Use(Operand, WithRetag),
    /// `[value; count]`.
    Repeat(Operand, Const),
    Ref(BorrowKind, Place),
    RawPtr(RawPtrKind, Place),
    Cast(CastKind, Operand, Ty),
    BinaryOp(BinOp, Box<(Operand, Operand)>),
    UnaryOp(UnOp, Operand),
    /// The discriminant of the enum in the place, as an `isize`.
    Discriminant(Place),
    /// A copy of a pointer that a place goes on to dereference, into a
    /// deref temporary (`Derefer`'s, until `EraseDerefTemps`).
    CopyForDeref(Place),
    Aggregate(Box<AggregateKind>, Vec<Operand>),
}

/// Whether a use retags the references it copies, as rustc's
/// `WithRetag`: what passes add to read a pointer (`Derefer`'s copies)
/// does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WithRetag {
    Yes,
    No,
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
