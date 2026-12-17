use bluing_hir::body::{ExprId, LocalId, PatId};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{ConstId, FnId, VariantId};
use bluing_ty::ty::{Mutability, Substs, Ty};
use la_arena::ArenaMap;

/// What type checking learned about one body. Every type is fully resolved.
#[derive(Debug, Default)]
pub struct TypeckResults {
    /// Whether checking the body found errors, or types that are errors
    /// (rustc's `tainted_by_errors`): its MIR is not built.
    pub tainted_by_errors: bool,
    pub expr_tys: ArenaMap<ExprId, Ty>,
    pub pat_tys: ArenaMap<PatId, Ty>,
    pub local_tys: ArenaMap<LocalId, Ty>,
    /// The function each method call calls.
    pub method_calls: ArenaMap<ExprId, FnId>,
    /// The generic arguments of each method call's function (its impl's
    /// first), and of each type-relative path to a constant (its impl's).
    pub call_substs: ArenaMap<ExprId, Substs>,
    /// What each type-relative path (`Type::item`) names.
    pub assoc_values: ArenaMap<ExprId, AssocValue>,
    /// The index of the field each field access reads.
    pub field_indices: ArenaMap<ExprId, usize>,
    /// The implicit conversions applied to an expression's value.
    pub adjustments: ArenaMap<ExprId, Adjustment>,
    /// The trait method each overloaded operator, index or dereference
    /// calls, with its arguments (the trait's first).
    pub overloaded: ArenaMap<ExprId, (FnId, Substs)>,
    /// What each `as` cast does.
    pub casts: ArenaMap<ExprId, CastKind>,
    /// The types of every field of the struct a struct literal with a
    /// base (`..base`) builds.
    pub fru_field_tys: ArenaMap<ExprId, Vec<Ty>>,
    /// The struct or variant each struct literal builds.
    pub struct_owners: ArenaMap<ExprId, FieldOwner>,
    /// How each binding binds its value.
    pub binding_modes: ArenaMap<PatId, BindingMode>,
    /// The references a pattern dereferences implicitly before matching
    /// (default binding modes), outermost first. The pattern's own type in
    /// [`TypeckResults::pat_tys`] is the type after them.
    pub pat_adjustments: ArenaMap<PatId, Vec<Ty>>,
    /// The struct or variant each struct, tuple struct or path pattern
    /// matches.
    pub pat_owners: ArenaMap<PatId, FieldOwner>,
}

/// How a binding binds the value it matches: by moving (or copying) it, or
/// by reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingMode {
    Move,
    Ref(Mutability),
}

/// What a path names through a type: `Point::new`, `Self::ORIGIN`,
/// `Self::Variant`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssocValue {
    Fn(FnId),
    Const(ConstId),
    Variant(VariantId),
}

/// Implicit conversions of an expression's value, in order: automatic
/// dereferences (method receivers, field access, indexing, deref
/// coercions), then an automatic borrow (method receivers, reborrows,
/// references to raw pointers), then pointer coercions; or the coercion of
/// `!` to the expected type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Adjustment {
    pub derefs: Vec<AutoDeref>,
    pub borrow: Option<AutoBorrow>,
    /// Whether a mutable `borrow` is two-phase, as rustc makes the
    /// borrows of method receivers, of the operands of overloaded compound
    /// assignments and the reborrows of call arguments: activated only when
    /// the call happens.
    pub two_phase: bool,
    pub pointer: Option<PointerCoercion>,
    pub never_to_any: bool,
    /// The type after the adjustments, when a coercion changed the type.
    pub target: Option<Ty>,
}

/// A borrow of a (dereferenced) value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutoBorrow {
    Ref(Mutability),
    RawPtr(Mutability),
}

/// A coercion of a pointer value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointerCoercion {
    /// A function item to a function pointer, `unsafe` or not (a safe
    /// function may become either; an `unsafe` one only `unsafe`).
    ReifyFnPointer(Safety),
    /// A safe function pointer to an `unsafe` one.
    UnsafeFnPointer,
    /// `*mut T` to `*const T`.
    MutToConstPointer,
    /// A pointer to a sized type to a pointer to an unsized one:
    /// `&[T; N]` to `&[T]`, `&S<[T; N]>` to `&S<[T]>`.
    Unsize,
    /// A raw pointer to an array to one to its first element: only in an
    /// `as` cast of a reference to an array, whose operand coerces to a
    /// raw pointer to the array first.
    ArrayToPointer,
}

/// Whether a function (pointer) is `unsafe` to call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Safety {
    Safe,
    Unsafe,
}

impl Safety {
    pub fn of(is_unsafe: bool) -> Safety {
        if is_unsafe {
            Safety::Unsafe
        } else {
            Safety::Safe
        }
    }
}

/// What an `as` cast does, after the adjustments of its operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    /// The operand coerces to the type: the cast changes nothing more.
    Coercion,
    /// Between integer and float types.
    Numeric,
    /// `bool` or `char` to an integer.
    PrimInt,
    /// `u8` to `char`.
    U8Char,
    /// A fieldless enum to an integer: its discriminant.
    Enum,
    /// A raw pointer to another.
    PtrPtr,
    /// A thin raw pointer to an integer: its address.
    PtrAddr,
    /// An integer to a thin raw pointer.
    AddrPtr,
    /// A function pointer to an integer.
    FnPtrAddr,
    /// A function pointer to a thin raw pointer.
    FnPtrPtr,
    /// A reference to an array, as a raw pointer to it, to a raw pointer to
    /// its first element.
    ArrayPtr,
}

/// One automatic dereference, and the type it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AutoDeref {
    pub step: DerefStep,
    pub target: Ty,
}

/// How a value is dereferenced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DerefStep {
    /// Of a reference or raw pointer.
    Builtin,
    /// Through `Deref::deref`, or `DerefMut::deref_mut` for a place used
    /// mutably.
    Overloaded(Mutability),
}
