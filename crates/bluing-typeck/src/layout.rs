//! The layout of each type, as rustc's `layout_of` computes it: scalars,
//! pointers (with a length for slices and `str`), arrays, tuples, structs
//! and enums from the layouts of their fields (`bluing_ty::layout::calc`).
//! Field types are normalized and pointees checked for `Sized` in the
//! where clauses of the code asking; layouts of types without parameters
//! are the same everywhere and kept in [`TyCx::layouts`].

use std::rc::Rc;

use bluing_hir::GenericOwner;
use bluing_hir::hir::Repr;
use bluing_hir::resolve::FieldOwner;
use bluing_ty::layout::calc::{self, CalcError, StructKind};
use bluing_ty::layout::{Integer, Layout, LayoutError, Primitive, Scalar, WrappingRange};
use bluing_ty::ty::{AdtId, Const, IntTy, Ty, TyKind, UintTy};

use crate::facts::{adt_field_owners, field_count};
use crate::infer::{InferCtxt, visit};
use crate::traits::{Solver, lang_predicate, param_env};

/// How many levels of types a layout looks through: a type that contains
/// itself (behind no pointer) never ends.
const LAYOUT_DEPTH: usize = 128;

impl Solver<'_, '_> {
    /// The layout of `ty`, or why it has none.
    pub fn layout_of(&mut self, ty: Ty) -> Result<Rc<Layout>, LayoutError> {
        self.layout_at(ty, 0)
    }

    fn layout_at(&mut self, ty: Ty, depth: usize) -> Result<Rc<Layout>, LayoutError> {
        let ty = self.normalize_erased(ty);
        let generic = has_params(&self.cx.interner, ty);
        if !generic && let Some(layout) = self.cx.layouts.get(&ty) {
            return layout.clone();
        }
        let layout = if depth > LAYOUT_DEPTH {
            Err(LayoutError::Unknown(ty))
        } else {
            self.layout_of_uncached(ty, depth).map(Rc::new)
        };
        if !generic {
            self.cx.layouts.insert(ty, layout.clone());
        }
        layout
    }

    fn layout_of_uncached(&mut self, ty: Ty, depth: usize) -> Result<Layout, LayoutError> {
        let scalar = |value: Primitive| calc::scalar(Scalar::full(value));
        let map = |result: Result<Layout, CalcError>| {
            result.map_err(|error| match error {
                CalcError::SizeOverflow => LayoutError::SizeOverflow(ty),
                CalcError::UnexpectedUnsized => LayoutError::Unknown(ty),
            })
        };
        Ok(match self.cx.interner.kind(ty).clone() {
            TyKind::Bool => calc::scalar(Scalar::Initialized {
                value: Primitive::Int(Integer::I8, false),
                valid_range: WrappingRange { start: 0, end: 1 },
            }),
            TyKind::Char => calc::scalar(Scalar::Initialized {
                value: Primitive::Int(Integer::I32, false),
                valid_range: WrappingRange {
                    start: 0,
                    end: 0x10FFFF,
                },
            }),
            TyKind::Int(int) => scalar(Primitive::Int(int_integer(int), true)),
            TyKind::Uint(uint) => scalar(Primitive::Int(uint_integer(uint), false)),
            TyKind::Float(float) => scalar(Primitive::Float(float)),
            TyKind::FnPtr(_) => calc::scalar(non_null_pointer()),
            TyKind::Never => calc::never_type(),
            TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => {
                let data = if matches!(self.cx.interner.kind(ty), TyKind::Ref(..)) {
                    non_null_pointer()
                } else {
                    Scalar::full(Primitive::Pointer)
                };
                if self.is_sized(pointee) {
                    return Ok(calc::scalar(data));
                }
                // A slice's or `str`'s length; anything else unsized is a
                // parameter that may be either, so has no layout yet.
                let tail = self.struct_tail(pointee, depth);
                match self.cx.interner.kind(tail) {
                    TyKind::Slice(_) | TyKind::Str => calc::scalar_pair(
                        data,
                        Scalar::full(Primitive::Int(Integer::ptr_sized(), false)),
                    ),
                    _ => return Err(LayoutError::Unknown(pointee)),
                }
            }
            TyKind::Array(element, length) => {
                let length = match length {
                    Const::Value(length) => length as u64,
                    // Normalizing evaluated it unless it depends on parameters.
                    Const::Param(_) | Const::Unevaluated(_) | Const::Infer(_) => {
                        return Err(LayoutError::Unknown(ty));
                    }
                    Const::Error => return Err(LayoutError::ReferencesError),
                };
                let element = self.layout_at(element, depth + 1)?;
                map(calc::array_like(&element, Some(length)))?
            }
            TyKind::Slice(element) => {
                let element = self.layout_at(element, depth + 1)?;
                map(calc::array_like(&element, None))?
            }
            TyKind::Str => {
                let element = scalar(Primitive::Int(Integer::I8, false));
                map(calc::array_like(&element, None))?
            }
            TyKind::FnDef(..) => calc::unit(true),
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                let kind = if tys.is_empty() {
                    StructKind::AlwaysSized
                } else {
                    StructKind::MaybeUnsized
                };
                let fields = tys
                    .into_iter()
                    .map(|ty| self.layout_at(ty, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                let fields: Vec<&Layout> = fields.iter().map(Rc::as_ref).collect();
                map(calc::univariant(&fields, Repr::default(), kind))?
            }
            TyKind::Adt(adt, substs) => {
                let owners = adt_field_owners(self.cx.hir, adt);
                let mut variants = Vec::with_capacity(owners.len());
                for &owner in &owners {
                    let mut fields = Vec::new();
                    for index in 0..field_count(self.cx.hir, owner) {
                        let field = self.field_ty(owner, index, substs);
                        fields.push(self.layout_at(field, depth + 1)?);
                    }
                    variants.push(fields);
                }
                let variants: Vec<Vec<&Layout>> = variants
                    .iter()
                    .map(|fields| fields.iter().map(Rc::as_ref).collect())
                    .collect();
                let hir = self.cx.hir;
                let (repr, discriminants) = match adt {
                    AdtId::Struct(id) => (hir.structs[id].repr, None),
                    AdtId::Enum(id) => {
                        let discriminants: Vec<i128> = hir.enums[id]
                            .variants
                            .iter()
                            .map(|&variant| self.cx.items.discriminants[variant])
                            .collect();
                        (hir.enums[id].repr, Some(discriminants))
                    }
                };
                let always_sized = match adt {
                    AdtId::Struct(id) => !self.tail_may_be_unsized(id, &owners),
                    AdtId::Enum(_) => true,
                };
                map(calc::struct_or_enum(
                    repr,
                    &variants,
                    discriminants.as_deref(),
                    always_sized,
                ))?
            }
            TyKind::Param(_) | TyKind::Alias(_) => return Err(LayoutError::Unknown(ty)),
            TyKind::Error => return Err(LayoutError::ReferencesError),
            TyKind::Infer(_) => unreachable!("layouts are of final types"),
        })
    }

    fn is_sized(&mut self, ty: Ty) -> bool {
        lang_predicate(self.cx, ty, "sized").is_some_and(|predicate| self.holds(predicate))
    }

    /// The last field of the last field of ... `ty`: what makes a struct
    /// unsized.
    fn struct_tail(&mut self, mut ty: Ty, depth: usize) -> Ty {
        for _ in depth..LAYOUT_DEPTH {
            match self.cx.interner.kind(ty).clone() {
                TyKind::Adt(AdtId::Struct(id), substs) => {
                    let owner = FieldOwner::Struct(id);
                    let Some(last) = field_count(self.cx.hir, owner).checked_sub(1) else {
                        return ty;
                    };
                    ty = self.field_ty(owner, last, substs);
                }
                TyKind::Tuple(list) => match self.cx.interner.tys(list).last() {
                    Some(&last) => ty = last,
                    None => return ty,
                },
                _ => return ty,
            }
        }
        ty
    }

    /// Whether the last field of struct `id` may be unsized: its type is not
    /// `Sized` with the struct's own where clauses.
    fn tail_may_be_unsized(&mut self, id: bluing_hir::StructId, owners: &[FieldOwner]) -> bool {
        let owner = owners[0];
        let Some(last) = field_count(self.cx.hir, owner).checked_sub(1) else {
            return false;
        };
        let generic_owner = GenericOwner::Struct(id);
        let identity = self.cx.identity_substs(generic_owner);
        let env = param_env(self.cx, generic_owner);
        let generics = bluing_ty::generics::generics_of(self.cx.hir, generic_owner);
        let mut infer = InferCtxt::default();
        let mut solver = Solver {
            cx: self.cx,
            consts: self.consts,
            infer: &mut infer,
            param_env: &env,
            generics: &generics,
            crate_id: self.crate_id,
            intercrate: false,
        };
        let tail = solver.field_ty(owner, last, identity);
        !solver.is_sized(tail)
    }
}

fn non_null_pointer() -> Scalar {
    Scalar::Initialized {
        value: Primitive::Pointer,
        valid_range: WrappingRange {
            start: 1,
            end: u128::from(u32::MAX),
        },
    }
}

fn int_integer(int: IntTy) -> Integer {
    match int {
        IntTy::I8 => Integer::I8,
        IntTy::I16 => Integer::I16,
        IntTy::I32 | IntTy::Isize => Integer::I32,
        IntTy::I64 => Integer::I64,
        IntTy::I128 => Integer::I128,
    }
}

fn uint_integer(uint: UintTy) -> Integer {
    match uint {
        UintTy::U8 => Integer::I8,
        UintTy::U16 => Integer::I16,
        UintTy::U32 | UintTy::Usize => Integer::I32,
        UintTy::U64 => Integer::I64,
        UintTy::U128 => Integer::I128,
    }
}

/// Whether `ty` mentions a type or const parameter or an associated type.
fn has_params(interner: &bluing_ty::ty::Interner, ty: Ty) -> bool {
    let mut found = false;
    visit(interner, ty, &mut |kind| match kind {
        TyKind::Param(_) | TyKind::Alias(_) | TyKind::Array(_, Const::Param(_)) => found = true,
        TyKind::Adt(_, substs) | TyKind::FnDef(_, substs)
            if interner
                .args(*substs)
                .iter()
                .any(|arg| matches!(arg, bluing_ty::ty::GenericArg::Const(Const::Param(_)))) =>
        {
            found = true;
        }
        _ => {}
    });
    found
}
