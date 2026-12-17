//! The type representation. Types, type lists and generic argument lists are
//! interned, so they are small `Copy` handles compared by identity.

use bluing_hir::{EnumId, FnId, StructId, TypeAliasId, VariantId};
use rustc_hash::FxHashMap;

/// An interned type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ty(u32);

/// An interned list of types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyList(u32);

/// An interned list of generic arguments, one per generic parameter of an
/// item (including its parent's), in parameter order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Substs(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdtId {
    Struct(StructId),
    Enum(EnumId),
}

/// Something that can be called like a function: a function, or the
/// constructor of a tuple struct or tuple variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallableId {
    Fn(FnId),
    StructCtor(StructId),
    VariantCtor(VariantId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mutability {
    Not,
    Mut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UintTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatTy {
    F32,
    F64,
}

/// A generic parameter, by its index among all the generic parameters in
/// scope (the parent item's first, then a trait's implicit `Self`, then the
/// item's own).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParamIndex(pub u32);

/// A lifetime as far as types are concerned. Type checking does not infer
/// lifetimes inside bodies (borrow checking does): it only tells them apart
/// ([`Region::Infer`]), and its results erase them ([`Region::Erased`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Region {
    Static,
    /// An early-bound lifetime parameter of the item (rustc's
    /// `ReEarlyParam`): a generic parameter, given by generic arguments.
    Param(ParamIndex),
    /// A lifetime bound by a binder (rustc's `ReBound`): a late-bound or
    /// elided lifetime of a function's signature, bound by it, or one of a
    /// function pointer type, bound by the type. The index counts the
    /// binders between the lifetime and the one binding it.
    Bound(DebruijnIndex, BoundRegion),
    /// A late-bound lifetime of the function whose body this is, freed from
    /// its signature's binder (rustc's `ReLateParam`).
    LateParam(BoundRegion),
    /// A lifetime a binder binds, standing for any lifetime while relating
    /// higher-ranked types (rustc's `RePlaceholder`): in a universe of its
    /// own.
    Placeholder(PlaceholderRegion),
    /// A lifetime inside a body, left for borrow checking.
    Erased,
    /// A lifetime inside a body while type checking it, where rustc's type
    /// checking has a region variable: each one made is new. Type checking
    /// only tells them apart, as rustc's decides by it whether a coercion of
    /// a reference reborrows.
    Infer(u32),
    Error,
}

/// A bound lifetime made a placeholder in `universe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceholderRegion {
    pub universe: u32,
    pub bound: BoundRegion,
}

/// How many binders out a bound lifetime's binder is: 0 for the innermost.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DebruijnIndex(pub u32);

impl DebruijnIndex {
    pub const INNERMOST: DebruijnIndex = DebruijnIndex(0);

    pub fn shifted_in(self) -> DebruijnIndex {
        DebruijnIndex(self.0 + 1)
    }

    pub fn shifted_out(self) -> DebruijnIndex {
        DebruijnIndex(self.0 - 1)
    }
}

/// A lifetime a binder binds: its variable, numbered within the binder,
/// and what it was written as.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundRegion {
    pub var: u32,
    pub kind: BoundRegionKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundRegionKind {
    /// Elided, or bound by a function pointer type (whose lifetimes are
    /// anonymous, so equal types are equal).
    Anon,
    /// A late-bound lifetime parameter of a function.
    Named(bluing_hir::GenericParamId),
}

/// The value of a constant generic argument or array length.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Const {
    /// The bits of an integer, `bool` or `char`.
    Value(u128),
    /// An anonymous constant not evaluated yet: normalizing evaluates it.
    Unevaluated(bluing_hir::AnonConstId),
    Param(ParamIndex),
    Infer(u32),
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GenericArg {
    Ty(Ty),
    Region(Region),
    Const(Const),
}

/// An inference variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InferTy {
    /// Any type.
    Ty(u32),
    /// An integer type, from an unsuffixed integer literal.
    Int(u32),
    /// A float type, from an unsuffixed float literal.
    Float(u32),
}

/// An associated type of a trait, for arguments of the trait (its `Self`
/// first): `<T as Iterator>::Item`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AliasTy {
    /// The associated type in the trait.
    pub item: TypeAliasId,
    pub substs: Substs,
}

/// A function signature: parameter types and the return type, last.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnSig {
    pub inputs_and_output: TyList,
    pub is_unsafe: bool,
    pub abi: Abi,
}

/// A function's calling convention (rustc's `ExternAbi`): Rust's, or C's
/// for the functions `std` imports from the host (`extern "C"` blocks).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Abi {
    #[default]
    Rust,
    C,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Bool,
    Char,
    Str,
    Never,
    Int(IntTy),
    Uint(UintTy),
    Float(FloatTy),
    Adt(AdtId, Substs),
    Ref(Region, Ty, Mutability),
    RawPtr(Ty, Mutability),
    Array(Ty, Const),
    Slice(Ty),
    Tuple(TyList),
    /// The type of a function item or constructor, unique to it.
    FnDef(CallableId, Substs),
    FnPtr(FnSig),
    Param(ParamIndex),
    /// An associated type that is not known to be any other type: one of a
    /// generic parameter, or not normalized yet.
    Alias(AliasTy),
    Infer(InferTy),
    /// A type that could not be determined; a diagnostic was reported.
    Error,
}

/// Owns every interned type and list.
/// What a type contains, computed when it is interned (rustc's
/// `TypeFlags`), so folders and visitors skip what they would not change.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeFlags(u16);

impl TypeFlags {
    pub const HAS_TY_PARAM: TypeFlags = TypeFlags(1 << 0);
    pub const HAS_RE_PARAM: TypeFlags = TypeFlags(1 << 1);
    pub const HAS_CT_PARAM: TypeFlags = TypeFlags(1 << 2);
    /// A lifetime that is not erased.
    pub const HAS_FREE_REGIONS: TypeFlags = TypeFlags(1 << 3);
    pub const HAS_ALIAS: TypeFlags = TypeFlags(1 << 4);
    pub const HAS_TY_INFER: TypeFlags = TypeFlags(1 << 5);
    pub const HAS_CT_INFER: TypeFlags = TypeFlags(1 << 6);
    pub const HAS_CT_UNEVALUATED: TypeFlags = TypeFlags(1 << 7);
    pub const HAS_ERROR: TypeFlags = TypeFlags(1 << 8);
    /// A lifetime bound by a binder: in a function pointer type, or a
    /// signature's.
    pub const HAS_RE_BOUND: TypeFlags = TypeFlags(1 << 9);
    pub const HAS_PARAM: TypeFlags =
        TypeFlags(Self::HAS_TY_PARAM.0 | Self::HAS_RE_PARAM.0 | Self::HAS_CT_PARAM.0);
    pub const HAS_INFER: TypeFlags = TypeFlags(Self::HAS_TY_INFER.0 | Self::HAS_CT_INFER.0);

    pub const fn union(self, other: TypeFlags) -> TypeFlags {
        TypeFlags(self.0 | other.0)
    }

    /// Whether any of `other`'s flags is set.
    pub fn intersects(self, other: TypeFlags) -> bool {
        self.0 & other.0 != 0
    }

    fn add(&mut self, other: TypeFlags) {
        self.0 |= other.0;
    }

    fn of_region(region: Region) -> TypeFlags {
        match region {
            Region::Erased => TypeFlags::default(),
            Region::Param(_) => TypeFlags(Self::HAS_RE_PARAM.0 | Self::HAS_FREE_REGIONS.0),
            Region::Error => TypeFlags(Self::HAS_ERROR.0 | Self::HAS_FREE_REGIONS.0),
            Region::Bound(..) => Self::HAS_RE_BOUND,
            Region::Static | Region::LateParam(_) | Region::Placeholder(_) | Region::Infer(_) => {
                Self::HAS_FREE_REGIONS
            }
        }
    }

    fn of_const(value: Const) -> TypeFlags {
        match value {
            Const::Value(_) => TypeFlags::default(),
            Const::Unevaluated(_) => Self::HAS_CT_UNEVALUATED,
            Const::Param(_) => Self::HAS_CT_PARAM,
            Const::Infer(_) => Self::HAS_CT_INFER,
            Const::Error => Self::HAS_ERROR,
        }
    }
}

#[derive(Default)]
pub struct Interner {
    tys: Vec<TyKind>,
    flags: Vec<TypeFlags>,
    ty_map: FxHashMap<TyKind, Ty>,
    ty_lists: Vec<Vec<Ty>>,
    ty_list_map: FxHashMap<Vec<Ty>, TyList>,
    substs: Vec<Vec<GenericArg>>,
    substs_map: FxHashMap<Vec<GenericArg>, Substs>,
}

impl Interner {
    pub fn intern(&mut self, kind: TyKind) -> Ty {
        if let Some(&ty) = self.ty_map.get(&kind) {
            return ty;
        }
        let ty = Ty(u32::try_from(self.tys.len()).expect("fewer than u32::MAX types"));
        let flags = self.compute_flags(&kind);
        self.flags.push(flags);
        self.tys.push(kind.clone());
        self.ty_map.insert(kind, ty);
        ty
    }

    pub fn kind(&self, ty: Ty) -> &TyKind {
        &self.tys[ty.0 as usize]
    }

    /// What `ty` contains.
    pub fn flags(&self, ty: Ty) -> TypeFlags {
        self.flags[ty.0 as usize]
    }

    /// What the arguments in `substs` contain.
    pub fn substs_flags(&self, substs: Substs) -> TypeFlags {
        let mut flags = TypeFlags::default();
        for &arg in self.args(substs) {
            flags.add(match arg {
                GenericArg::Ty(ty) => self.flags(ty),
                GenericArg::Region(region) => TypeFlags::of_region(region),
                GenericArg::Const(value) => TypeFlags::of_const(value),
            });
        }
        flags
    }

    fn compute_flags(&self, kind: &TyKind) -> TypeFlags {
        let mut flags = TypeFlags::default();
        let list = |flags: &mut TypeFlags, list: TyList| {
            for &ty in self.tys(list) {
                flags.add(self.flags(ty));
            }
        };
        match *kind {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_) => {}
            TyKind::Param(_) => flags.add(TypeFlags::HAS_TY_PARAM),
            TyKind::Infer(_) => flags.add(TypeFlags::HAS_TY_INFER),
            TyKind::Error => flags.add(TypeFlags::HAS_ERROR),
            TyKind::Adt(_, substs) | TyKind::FnDef(_, substs) => {
                flags.add(self.substs_flags(substs))
            }
            TyKind::Alias(alias) => {
                flags.add(TypeFlags::HAS_ALIAS);
                flags.add(self.substs_flags(alias.substs));
            }
            TyKind::Ref(region, ty, _) => {
                flags.add(TypeFlags::of_region(region));
                flags.add(self.flags(ty));
            }
            TyKind::RawPtr(ty, _) | TyKind::Slice(ty) => flags.add(self.flags(ty)),
            TyKind::Array(ty, len) => {
                flags.add(self.flags(ty));
                flags.add(TypeFlags::of_const(len));
            }
            TyKind::Tuple(tys) => list(&mut flags, tys),
            TyKind::FnPtr(sig) => list(&mut flags, sig.inputs_and_output),
        }
        flags
    }

    pub fn ty_list(&mut self, tys: Vec<Ty>) -> TyList {
        if let Some(&list) = self.ty_list_map.get(&tys) {
            return list;
        }
        let list = TyList(u32::try_from(self.ty_lists.len()).expect("fewer than u32::MAX lists"));
        self.ty_lists.push(tys.clone());
        self.ty_list_map.insert(tys, list);
        list
    }

    pub fn tys(&self, list: TyList) -> &[Ty] {
        &self.ty_lists[list.0 as usize]
    }

    pub fn substs(&mut self, args: Vec<GenericArg>) -> Substs {
        if let Some(&substs) = self.substs_map.get(&args) {
            return substs;
        }
        let substs = Substs(u32::try_from(self.substs.len()).expect("fewer than u32::MAX lists"));
        self.substs.push(args.clone());
        self.substs_map.insert(args, substs);
        substs
    }

    pub fn args(&self, substs: Substs) -> &[GenericArg] {
        &self.substs[substs.0 as usize]
    }

    pub fn unit(&mut self) -> Ty {
        let empty = self.ty_list(Vec::new());
        self.intern(TyKind::Tuple(empty))
    }

    pub fn error(&mut self) -> Ty {
        self.intern(TyKind::Error)
    }

    pub fn never(&mut self) -> Ty {
        self.intern(TyKind::Never)
    }

    pub fn bool(&mut self) -> Ty {
        self.intern(TyKind::Bool)
    }

    pub fn usize(&mut self) -> Ty {
        self.intern(TyKind::Uint(UintTy::Usize))
    }

    pub fn empty_substs(&mut self) -> Substs {
        self.substs(Vec::new())
    }

    /// The parameter and return types of a signature.
    pub fn sig_parts(&self, sig: FnSig) -> (&[Ty], Ty) {
        let all = self.tys(sig.inputs_and_output);
        let (output, inputs) = all.split_last().expect("a signature has a return type");
        (inputs, *output)
    }

    pub fn is_unit(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Tuple(list) if self.tys(*list).is_empty())
    }
}
