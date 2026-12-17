//! `as` casts, checked as rustc checks them: once inference is done (after
//! literal fallback, so `let x = 66; x as char` casts an `i32`). A cast
//! whose operand coerces to the type is that coercion; otherwise both types
//! must be ones a cast converts between: numbers, `bool`, `char`, fieldless
//! enums, raw pointers (by what their pointees' metadata allows) and
//! function pointers. References are coerced to raw pointers first (or, an
//! array's, to a pointer to its first element), function items to function
//! pointers.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{Fields, TypeRef};
use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{AdtId, AliasTy, InferTy, Mutability, ParamIndex, Ty, TyKind, UintTy};

use crate::fn_ctxt::{Expectation, FnCtxt};
use crate::results::CastKind;

/// A cast whose types are checked at the end of the body.
pub struct DeferredCast {
    cast: ExprId,
    operand: ExprId,
    from: Ty,
    to: Ty,
}

/// The kinds of types casts convert between (rustc's `CastTy`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Category {
    Int(IntKind),
    Float,
    Ptr(Ty, Mutability),
    FnPtr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IntKind {
    Bool,
    Char,
    Enum,
    U8,
    Other,
}

/// What a raw pointer to a type carries besides the address.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PointerKind {
    Thin,
    /// A length: slices and `str`.
    Length,
    /// Whatever a parameter's or an associated type's pointers carry.
    OfParam(ParamIndex),
    OfAlias(AliasTy),
}

enum CastError {
    NonScalar,
    ToBool,
    ToChar,
    /// Invalid, with advice on the way to do it.
    Invalid(&'static str),
    ThinToWide,
    UnknownPointerKind,
}

/// How many struct tails [`FnCtxt::pointer_kind`] follows.
const TAIL_LIMIT: usize = 128;

impl FnCtxt<'_, '_> {
    pub fn check_cast(&mut self, cast: ExprId, operand: ExprId, ty: &TypeRef) -> Ty {
        let to = self.lower_body_ty(ty);
        let to = self.resolve(to);
        let from = self.check_expr_with(operand, Expectation::CastableTo(to));
        if let TyKind::Slice(_) = self.kind(to) {
            self.report_unsized_cast(cast, from, to);
            return self.cx.interner.error();
        }
        self.deferred_casts.push(DeferredCast {
            cast,
            operand,
            from,
            to,
        });
        to
    }

    /// Checks the body's casts, now that inference is done.
    pub fn check_casts(&mut self) {
        for cast in std::mem::take(&mut self.deferred_casts) {
            let from = self.structurally_resolve(cast.from);
            let to = self.structurally_resolve(cast.to);
            let unknown =
                |kind: &TyKind| matches!(kind, TyKind::Infer(InferTy::Ty(_)) | TyKind::Error);
            // An unknown type is reported as such.
            if unknown(&self.kind(from)) || unknown(&self.kind(to)) {
                continue;
            }
            if !self.is_sized(to) && !self.has_unknowns(to) {
                self.report_unsized_cast(cast.cast, from, to);
                continue;
            }
            let operand_range = self.coercion_range(cast.operand);
            if let Some(coercion) = self.try_coerce(from, to, operand_range) {
                self.apply_coercion(cast.operand, coercion, to, operand_range);
                self.results.casts.insert(cast.cast, CastKind::Coercion);
                continue;
            }
            match self.cast_kind(&cast, from, to) {
                Ok(kind) => {
                    self.results.casts.insert(cast.cast, kind);
                }
                Err(error) => self.report_cast_error(cast.cast, from, to, error),
            }
        }
    }

    fn cast_kind(&mut self, cast: &DeferredCast, from: Ty, to: Ty) -> Result<CastKind, CastError> {
        let range = self.coercion_range(cast.operand);
        let Some(to_category) = self.category(to) else {
            return Err(CastError::NonScalar);
        };
        let from_category = match self.category(from) {
            Some(category) => category,
            None => match self.kind(from) {
                // A function item is reified first.
                TyKind::FnDef(callable, substs) => {
                    let sig = self.fn_item_sig(callable, substs, range);
                    let pointer = self.intern(TyKind::FnPtr(sig));
                    let coercion = self
                        .try_coerce(from, pointer, range)
                        .ok_or(CastError::NonScalar)?;
                    self.apply_coercion(cast.operand, coercion, pointer, range);
                    Category::FnPtr
                }
                // A reference is cast as the raw pointer it coerces to,
                // which the coercion attempt has ruled out; but a reference
                // to an array may become a pointer to its first element.
                TyKind::Ref(_, pointee, from_mutability) => {
                    return match to_category {
                        Category::Int(_) | Category::Float => match self.kind(pointee) {
                            TyKind::Int(_)
                            | TyKind::Uint(_)
                            | TyKind::Float(_)
                            | TyKind::Infer(InferTy::Int(_) | InferTy::Float(_)) => {
                                Err(CastError::Invalid("dereference the expression"))
                            }
                            _ => Err(CastError::Invalid("cast through a raw pointer first")),
                        },
                        Category::Ptr(element, to_mutability) => self.array_ptr_cast(
                            cast.operand,
                            from,
                            (pointee, from_mutability),
                            (element, to_mutability),
                        ),
                        _ => Err(CastError::NonScalar),
                    };
                }
                _ => return Err(CastError::NonScalar),
            },
        };
        use Category::{Float, FnPtr, Int, Ptr};
        match (from_category, to_category) {
            (_, Int(IntKind::Enum) | FnPtr) => Err(CastError::NonScalar),
            (_, Int(IntKind::Bool)) => Err(CastError::ToBool),
            (Int(IntKind::U8), Int(IntKind::Char)) => Ok(CastKind::U8Char),
            (_, Int(IntKind::Char)) => Err(CastError::ToChar),
            (Int(IntKind::Bool | IntKind::Enum | IntKind::Char), Float) => {
                Err(CastError::Invalid("cast through an integer first"))
            }
            (Int(IntKind::Bool | IntKind::Enum | IntKind::Char) | Float, Ptr(..))
            | (Ptr(..) | FnPtr, Float) => Err(CastError::Invalid("")),
            (Ptr(source, _), Ptr(target, _)) => self.ptr_ptr_cast(source, target),
            (Ptr(source, _), Int(_)) => match self.pointer_kind(source) {
                None => Err(CastError::UnknownPointerKind),
                Some(PointerKind::Thin) => Ok(CastKind::PtrAddr),
                Some(_) => Err(CastError::Invalid("cast through a thin pointer first")),
            },
            (FnPtr, Int(_)) => Ok(CastKind::FnPtrAddr),
            (Int(_), Ptr(target, _)) => match self.pointer_kind(target) {
                None => Err(CastError::UnknownPointerKind),
                Some(PointerKind::Thin) => Ok(CastKind::AddrPtr),
                Some(_) => Err(CastError::Invalid(
                    "an integer cannot become a wide pointer",
                )),
            },
            (FnPtr, Ptr(target, _)) => match self.pointer_kind(target) {
                None => Err(CastError::UnknownPointerKind),
                Some(PointerKind::Thin) => Ok(CastKind::FnPtrPtr),
                Some(_) => Err(CastError::Invalid("")),
            },
            (Int(IntKind::Enum), Int(_)) => Ok(CastKind::Enum),
            (Int(IntKind::Bool | IntKind::Char), Int(_)) => Ok(CastKind::PrimInt),
            (Int(_) | Float, Int(_) | Float) => Ok(CastKind::Numeric),
        }
    }

    /// `&[T; N]` (or `&mut`) to `*const T` (or `*mut T` from `&mut`).
    fn array_ptr_cast(
        &mut self,
        operand: ExprId,
        from: Ty,
        (pointee, from_mutability): (Ty, Mutability),
        (element, to_mutability): (Ty, Mutability),
    ) -> Result<CastKind, CastError> {
        let allowed = from_mutability == to_mutability || to_mutability == Mutability::Not;
        let pointee = self.structurally_resolve(pointee);
        let TyKind::Array(array_element, _) = self.kind(pointee) else {
            return Err(CastError::Invalid(""));
        };
        if !allowed || !self.unify_or_rollback(array_element, element) {
            return Err(CastError::Invalid(""));
        }
        let range = self.coercion_range(operand);
        let array_ptr = self.intern(TyKind::RawPtr(pointee, from_mutability));
        let coercion = self
            .try_coerce(from, array_ptr, range)
            .expect("a reference coerces to a raw pointer to its pointee");
        self.apply_coercion(operand, coercion, array_ptr, range);
        Ok(CastKind::ArrayPtr)
    }

    /// Between raw pointers, the metadata must stay what it is, or be
    /// dropped.
    fn ptr_ptr_cast(&mut self, source: Ty, target: Ty) -> Result<CastKind, CastError> {
        let source_kind = self.pointer_kind(source);
        let Some(target_kind) = self.pointer_kind(target) else {
            return Err(CastError::UnknownPointerKind);
        };
        if target_kind == PointerKind::Thin {
            return Ok(CastKind::PtrPtr);
        }
        match source_kind {
            None => Err(CastError::UnknownPointerKind),
            Some(PointerKind::Thin) => Err(CastError::ThinToWide),
            Some(kind) if kind == target_kind => Ok(CastKind::PtrPtr),
            Some(_) => Err(CastError::Invalid("")),
        }
    }

    fn category(&mut self, ty: Ty) -> Option<Category> {
        Some(match self.kind(ty) {
            TyKind::Bool => Category::Int(IntKind::Bool),
            TyKind::Char => Category::Int(IntKind::Char),
            TyKind::Uint(UintTy::U8) => Category::Int(IntKind::U8),
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Infer(InferTy::Int(_)) => {
                Category::Int(IntKind::Other)
            }
            TyKind::Float(_) | TyKind::Infer(InferTy::Float(_)) => Category::Float,
            TyKind::Adt(AdtId::Enum(id), _) if self.is_fieldless_enum(id) => {
                Category::Int(IntKind::Enum)
            }
            TyKind::RawPtr(pointee, mutability) => Category::Ptr(pointee, mutability),
            TyKind::FnPtr(_) => Category::FnPtr,
            _ => return None,
        })
    }

    /// An enum whose variants have no fields, and only unit variants an
    /// explicit discriminant (rustc's "payload-free").
    fn is_fieldless_enum(&self, id: bluing_hir::EnumId) -> bool {
        let hir = self.cx.hir;
        hir.enums[id].variants.iter().all(|&variant| {
            let variant = &hir.variants[variant];
            match &variant.fields {
                Fields::Unit => true,
                Fields::Tuple(fields) | Fields::Record(fields) => {
                    fields.is_empty() && variant.discriminant.is_none()
                }
            }
        })
    }

    /// What pointers to `ty` carry, or `None` while that is not known.
    fn pointer_kind(&mut self, ty: Ty) -> Option<PointerKind> {
        let mut ty = self.structurally_resolve(ty);
        for _ in 0..TAIL_LIMIT {
            if self.is_sized(ty) {
                return Some(PointerKind::Thin);
            }
            ty = match self.kind(ty) {
                TyKind::Slice(_) | TyKind::Str => return Some(PointerKind::Length),
                TyKind::Param(param) => return Some(PointerKind::OfParam(param)),
                TyKind::Alias(alias) => return Some(PointerKind::OfAlias(alias)),
                TyKind::Infer(_) => return None,
                TyKind::Adt(AdtId::Struct(id), substs) => {
                    let owner = FieldOwner::Struct(id);
                    let Some(&last) = self.cx.items.fields[&owner].last() else {
                        return Some(PointerKind::Thin);
                    };
                    let last = bluing_ty::fold::subst(&mut self.cx.interner, last, substs);
                    let last = self.erase_regions(last);
                    let last = self.solver().normalize(last, 0).0;
                    self.structurally_resolve(last)
                }
                TyKind::Tuple(list) => match self.cx.interner.tys(list).last() {
                    Some(&last) => self.structurally_resolve(last),
                    None => return Some(PointerKind::Thin),
                },
                _ => return Some(PointerKind::Thin),
            };
        }
        None
    }

    fn is_sized(&mut self, ty: Ty) -> bool {
        match crate::traits::lang_predicate(self.cx, ty, "sized") {
            Some(predicate) => self.solver().holds(predicate),
            None => true,
        }
    }

    fn has_unknowns(&mut self, ty: Ty) -> bool {
        let ty = self.resolve(ty);
        let mut found = false;
        crate::infer::visit(&self.cx.interner, ty, &mut |kind| {
            found |= matches!(kind, TyKind::Infer(_));
        });
        found
    }

    fn report_unsized_cast(&mut self, cast: ExprId, from: Ty, to: Ty) {
        let range = self.expr_range(cast);
        let message = format!(
            "cast to unsized type: `{}` as `{}`",
            self.display(from),
            self.display(to)
        );
        self.error(range, Code::Cast, message);
    }

    fn report_cast_error(&mut self, cast: ExprId, from: Ty, to: Ty, error: CastError) {
        let range: TextRange = self.expr_range(cast);
        let (from, to) = (self.display(from), self.display(to));
        let (code, message) = match error {
            CastError::NonScalar => (
                Code::Cast,
                format!("non-primitive cast: `{from}` as `{to}`"),
            ),
            CastError::ToBool => (Code::Cast, format!("cannot cast `{from}` as `bool`")),
            CastError::ToChar => (
                Code::Cast,
                format!("only `u8` can be cast as `char`, not `{from}`"),
            ),
            CastError::Invalid("") => {
                (Code::Cast, format!("casting `{from}` as `{to}` is invalid"))
            }
            CastError::Invalid(advice) => (
                Code::Cast,
                format!("casting `{from}` as `{to}` is invalid: {advice}"),
            ),
            CastError::ThinToWide => (
                Code::Cast,
                format!("cannot cast thin pointer `{from}` to wide pointer `{to}`"),
            ),
            CastError::UnknownPointerKind => (
                Code::Inference,
                format!(
                    "cannot cast `{from}` as `{to}`: the kind of pointer is not known; add type annotations"
                ),
            ),
        };
        self.error(range, code, message);
    }
}
