//! The types of rvalues, and whether their operands have the types the
//! operation needs.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{AdtId, Const, Mutability, Region, Ty, TyKind};

use super::Validator;
use crate::mir::{AggregateKind, BinOp, BorrowKind, CastKind, Operand, RawPtrKind, Rvalue, UnOp};

impl Validator<'_, '_> {
    pub(super) fn rvalue_ty(&mut self, rvalue: &Rvalue) -> Option<Ty> {
        let interner = |v: &mut Self, kind: TyKind| v.cx.interner.intern(kind);
        Some(match rvalue {
            Rvalue::Use(operand, _) => self.operand_ty(operand)?,
            Rvalue::CopyForDeref(place) => self.place_ty(place)?,
            Rvalue::Repeat(operand, count) => {
                let element = self.operand_ty(operand)?;
                interner(self, TyKind::Array(element, *count))
            }
            Rvalue::Ref(kind, place) => {
                let pointee = self.place_ty(place)?;
                let mutability = match kind {
                    BorrowKind::Mut { .. } => Mutability::Mut,
                    BorrowKind::Shared | BorrowKind::Fake(_) => Mutability::Not,
                };
                interner(self, TyKind::Ref(Region::Erased, pointee, mutability))
            }
            Rvalue::RawPtr(kind, place) => {
                let pointee = self.place_ty(place)?;
                let mutability = match kind {
                    RawPtrKind::Mut => Mutability::Mut,
                    RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata => Mutability::Not,
                };
                interner(self, TyKind::RawPtr(pointee, mutability))
            }
            Rvalue::Cast(kind, operand, ty) => {
                let from = self.operand_ty(operand)?;
                self.cast(*kind, from, *ty);
                *ty
            }
            Rvalue::BinaryOp(op, operands) => {
                let lhs = self.operand_ty(&operands.0)?;
                let rhs = self.operand_ty(&operands.1)?;
                self.binary_op(*op, lhs, rhs)?
            }
            Rvalue::UnaryOp(op, operand) => {
                let ty = self.operand_ty(operand)?;
                let kind = self.cx.interner.kind(ty).clone();
                match (op, &kind) {
                    (UnOp::Not, TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_))
                    | (UnOp::Neg, TyKind::Int(_) | TyKind::Float(_)) => ty,
                    (
                        UnOp::PtrMetadata,
                        TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _),
                    ) if matches!(self.cx.interner.kind(*pointee), TyKind::Slice(_)) => {
                        self.cx.interner.usize()
                    }
                    _ => {
                        self.fail(format!("{op:?} of {kind:?}"));
                        return None;
                    }
                }
            }
            Rvalue::Discriminant(place) => {
                let ty = self.place_ty(place)?;
                if !matches!(self.cx.interner.kind(ty), TyKind::Adt(AdtId::Enum(_), _)) {
                    self.fail("the discriminant of a value that is not an enum".into());
                }
                interner(self, TyKind::Int(bluing_ty::ty::IntTy::Isize))
            }
            Rvalue::Aggregate(kind, operands) => self.aggregate(kind, operands)?,
        })
    }

    fn binary_op(&mut self, op: BinOp, lhs: Ty, rhs: Ty) -> Option<Ty> {
        let lhs_kind = self.cx.interner.kind(lhs).clone();
        let rhs_kind = self.cx.interner.kind(rhs).clone();
        let is_int = |kind: &TyKind| matches!(kind, TyKind::Int(_) | TyKind::Uint(_));
        match op {
            BinOp::Shl | BinOp::Shr => {
                if !is_int(&lhs_kind) || !is_int(&rhs_kind) {
                    self.fail(format!("{op:?} of {lhs_kind:?} by {rhs_kind:?}"));
                    return None;
                }
                return Some(lhs);
            }
            _ => self.expect_same(lhs, rhs, "operand"),
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if !is_int(&lhs_kind) && !matches!(lhs_kind, TyKind::Float(_)) {
                    self.fail(format!("{op:?} of {lhs_kind:?}"));
                }
                Some(lhs)
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                if !is_int(&lhs_kind) && lhs_kind != TyKind::Bool {
                    self.fail(format!("{op:?} of {lhs_kind:?}"));
                }
                Some(lhs)
            }
            BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow => {
                if !is_int(&lhs_kind) {
                    self.fail(format!("{op:?} of {lhs_kind:?}"));
                }
                let bool_ty = self.cx.interner.bool();
                let list = self.cx.interner.ty_list(vec![lhs, bool_ty]);
                Some(self.cx.interner.intern(TyKind::Tuple(list)))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if !matches!(
                    lhs_kind,
                    TyKind::Bool
                        | TyKind::Char
                        | TyKind::Int(_)
                        | TyKind::Uint(_)
                        | TyKind::Float(_)
                        | TyKind::RawPtr(..)
                        | TyKind::FnPtr(_)
                ) {
                    self.fail(format!("{op:?} of {lhs_kind:?}"));
                }
                Some(self.cx.interner.bool())
            }
            BinOp::Shl | BinOp::Shr => unreachable!("handled above"),
        }
    }

    fn cast(&mut self, kind: CastKind, from: Ty, to: Ty) {
        let from_kind = self.cx.interner.kind(from).clone();
        let to_kind = self.cx.interner.kind(to).clone();
        let int_like = |k: &TyKind| {
            matches!(
                k,
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
            )
        };
        let is_int = |k: &TyKind| matches!(k, TyKind::Int(_) | TyKind::Uint(_));
        let ok = match kind {
            // Types that are the same but for lifetimes.
            CastKind::Subtype => {
                let from = bluing_ty::fold::erase_regions(&mut self.cx.interner, from);
                let to = bluing_ty::fold::erase_regions(&mut self.cx.interner, to);
                self.same_but_for_binders(from, to)
            }
            CastKind::IntToInt => int_like(&from_kind) && int_like(&to_kind),
            CastKind::IntToFloat => int_like(&from_kind) && matches!(to_kind, TyKind::Float(_)),
            CastKind::FloatToInt => matches!(from_kind, TyKind::Float(_)) && is_int(&to_kind),
            CastKind::FloatToFloat => {
                matches!(from_kind, TyKind::Float(_)) && matches!(to_kind, TyKind::Float(_))
            }
            CastKind::PtrToPtr => {
                matches!(from_kind, TyKind::RawPtr(..)) && matches!(to_kind, TyKind::RawPtr(..))
            }
            CastKind::FnPtrToPtr => {
                matches!(from_kind, TyKind::FnPtr(_)) && matches!(to_kind, TyKind::RawPtr(..))
            }
            CastKind::PointerExposeProvenance => {
                matches!(from_kind, TyKind::RawPtr(..) | TyKind::FnPtr(_)) && is_int(&to_kind)
            }
            CastKind::PointerWithExposedProvenance => {
                is_int(&from_kind) && matches!(to_kind, TyKind::RawPtr(..))
            }
            CastKind::PointerCoercion(coercion, _) => {
                use bluing_typeck::PointerCoercion as P;
                match coercion {
                    P::ReifyFnPointer(safety) => {
                        matches!(from_kind, TyKind::FnDef(..))
                            && matches!(to_kind, TyKind::FnPtr(sig) if bluing_typeck::Safety::of(sig.is_unsafe) == safety)
                    }
                    P::UnsafeFnPointer => matches!(
                        (&from_kind, &to_kind),
                        (TyKind::FnPtr(a), TyKind::FnPtr(b)) if !a.is_unsafe && b.is_unsafe
                    ),
                    P::MutToConstPointer => matches!(
                        (&from_kind, &to_kind),
                        (TyKind::RawPtr(a, Mutability::Mut), TyKind::RawPtr(b, Mutability::Not)) if a == b
                    ),
                    P::ArrayToPointer => match (&from_kind, &to_kind) {
                        (TyKind::RawPtr(array, _), TyKind::RawPtr(element, _)) => matches!(
                            self.cx.interner.kind(*array),
                            TyKind::Array(e, _) if e == element
                        ),
                        _ => false,
                    },
                    P::Unsize => matches!(
                        (&from_kind, &to_kind),
                        (TyKind::Ref(..), TyKind::Ref(..))
                            | (TyKind::RawPtr(..), TyKind::RawPtr(..))
                    ),
                }
            }
        };
        if !ok {
            self.fail(format!("a cast {kind:?} from {from_kind:?} to {to_kind:?}"));
        }
    }

    fn aggregate(&mut self, kind: &AggregateKind, operands: &[Operand]) -> Option<Ty> {
        let mut tys = Vec::new();
        for operand in operands {
            tys.push(self.operand_ty(operand)?);
        }
        Some(match kind {
            AggregateKind::Array(element) => {
                for &ty in &tys {
                    self.expect_subtype(*element, ty, "array element");
                }
                let len = Const::Value(tys.len() as u128);
                self.cx.interner.intern(TyKind::Array(*element, len))
            }
            AggregateKind::Tuple => {
                let list = self.cx.interner.ty_list(tys);
                self.cx.interner.intern(TyKind::Tuple(list))
            }
            AggregateKind::Adt {
                adt,
                variant,
                substs,
            } => {
                let owner = match (adt, variant) {
                    (AdtId::Struct(id), None) => FieldOwner::Struct(*id),
                    (AdtId::Enum(id), Some(variant))
                        if self.cx.hir.variants[*variant].parent == *id =>
                    {
                        FieldOwner::Variant(*variant)
                    }
                    _ => {
                        self.fail(format!("an aggregate of {adt:?} as {variant:?}"));
                        return None;
                    }
                };
                let count = bluing_typeck::field_count(self.cx.hir, owner);
                if count != tys.len() {
                    self.fail(format!("{} fields for {count}", tys.len()));
                } else {
                    for (index, ty) in tys.into_iter().enumerate() {
                        let field = self
                            .env
                            .field_ty(self.cx, self.consts, owner, index, *substs);
                        // A field's value may be of a subtype of its type,
                        // in runtime MIR too.
                        self.expect_subtype(field, ty, "field");
                    }
                }
                self.cx.interner.intern(TyKind::Adt(*adt, *substs))
            }
        })
    }
}
