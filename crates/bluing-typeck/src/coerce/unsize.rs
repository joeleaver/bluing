//! Unsizing coercions: a pointer to a sized type becomes a pointer to an
//! unsized one (rustc's `CoerceUnsized` impls of references and raw
//! pointers, and its built-in `Unsize`): `[T; N]` to `[T]`, and a struct
//! whose last field unsizes, `S<[T; N]>` to `S<[T]>`.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::fold::{TyFolder, subst, super_fold_ty};
use bluing_ty::ty::{AdtId, Const, GenericArg, InferTy, Interner, ParamIndex, Substs, Ty, TyKind};

use super::{Coercion, coerce_mutbls};
use crate::fn_ctxt::FnCtxt;
use crate::results::{Adjustment, AutoBorrow, AutoDeref, DerefStep, PointerCoercion};

/// How many struct tails unsizing and [`FnCtxt::struct_tail`] follow.
const TAIL_LIMIT: usize = 128;

impl FnCtxt<'_, '_> {
    /// `a` to `b` by unsizing the pointee, reborrowing a reference first.
    /// The result is `b` itself: its pointee and mutability are the target.
    pub(super) fn coerce_unsized(&mut self, a: Ty, b: Ty) -> Option<Coercion> {
        let (source, from, target, to, borrow) = match (self.kind(a), self.kind(b)) {
            (TyKind::Ref(_, source, from), TyKind::Ref(_, target, to)) => {
                (source, from, target, to, Some(AutoBorrow::Ref(to)))
            }
            (TyKind::Ref(_, source, from), TyKind::RawPtr(target, to)) => {
                (source, from, target, to, Some(AutoBorrow::RawPtr(to)))
            }
            (TyKind::RawPtr(source, from), TyKind::RawPtr(target, to)) => {
                (source, from, target, to, None)
            }
            _ => return None,
        };
        if !coerce_mutbls(from, to) || !self.unsize_in_snapshot(source, target) {
            return None;
        }
        Some(Coercion {
            adjustment: Adjustment {
                derefs: borrow
                    .map(|_| AutoDeref {
                        step: DerefStep::Builtin,
                        target: source,
                    })
                    .into_iter()
                    .collect(),
                borrow,
                pointer: Some(PointerCoercion::Unsize),
                ..Adjustment::default()
            },
            ..Coercion::default()
        })
    }

    /// Whether `source` unsizes to `target`, unifying what that needs. The
    /// types it compares are found first, so that the snapshot undone on
    /// failure holds unifications only.
    fn unsize_in_snapshot(&mut self, source: Ty, target: Ty) -> bool {
        let mut pairs = Vec::new();
        if !self.unsize_pairs(source, target, 0, &mut pairs) {
            return false;
        }
        let snapshot = self.infer.snapshot();
        let unified = pairs.into_iter().all(|pair| match pair {
            (GenericArg::Ty(a), GenericArg::Ty(b)) => self.unify(a, b),
            (GenericArg::Const(a), GenericArg::Const(b)) => self.infer.unify_consts(a, b).is_ok(),
            _ => true,
        });
        if unified {
            self.infer.commit(snapshot);
        } else {
            self.infer.rollback_to(snapshot);
        }
        unified
    }

    /// rustc's built-in `source: Unsize<target>`, as the arguments that
    /// must be equal for it to hold. It fails when either type is not known
    /// yet (rustc gives up on the coercion then).
    fn unsize_pairs(
        &mut self,
        source: Ty,
        target: Ty,
        depth: usize,
        pairs: &mut Vec<(GenericArg, GenericArg)>,
    ) -> bool {
        let source = self.structurally_resolve(source);
        let target = self.structurally_resolve(target);
        match (self.kind(source), self.kind(target)) {
            (TyKind::Infer(InferTy::Ty(_)), _) | (_, TyKind::Infer(InferTy::Ty(_))) => false,
            (TyKind::Array(element, _), TyKind::Slice(target_element)) => {
                pairs.push((GenericArg::Ty(element), GenericArg::Ty(target_element)));
                true
            }
            (
                TyKind::Adt(AdtId::Struct(id), source_substs),
                TyKind::Adt(AdtId::Struct(target_id), target_substs),
            ) if id == target_id && depth < TAIL_LIMIT => self.unsize_struct(
                FieldOwner::Struct(id),
                source_substs,
                target_substs,
                depth,
                pairs,
            ),
            _ => false,
        }
    }

    /// A struct unsizes through its last field: the parameters only that
    /// field mentions may change, as long as the field unsizes.
    fn unsize_struct(
        &mut self,
        owner: FieldOwner,
        source_substs: Substs,
        target_substs: Substs,
        depth: usize,
        pairs: &mut Vec<(GenericArg, GenericArg)>,
    ) -> bool {
        let fields = self.cx.items.fields[&owner].clone();
        let Some((&tail, others)) = fields.split_last() else {
            return false;
        };
        let mut in_tail = Vec::new();
        params_in(&mut self.cx.interner, tail, &mut in_tail);
        let mut in_others = Vec::new();
        for &field in others {
            params_in(&mut self.cx.interner, field, &mut in_others);
        }
        let unsizing: Vec<u32> = in_tail
            .into_iter()
            .filter(|param| !in_others.contains(param))
            .collect();
        if unsizing.is_empty() {
            return false;
        }
        // Every other argument stays as it is.
        let source_args = self.cx.interner.args(source_substs).to_vec();
        let target_args = self.cx.interner.args(target_substs).to_vec();
        for (index, pair) in source_args.into_iter().zip(target_args).enumerate() {
            if !unsizing.contains(&(index as u32)) {
                pairs.push(pair);
            }
        }
        let source_tail = self.tail_with(tail, source_substs);
        let target_tail = self.tail_with(tail, target_substs);
        self.unsize_pairs(source_tail, target_tail, depth + 1, pairs)
    }

    /// A struct's last field for the given arguments, normalized as far as
    /// possible (the struct type is well-formed already).
    fn tail_with(&mut self, tail: Ty, substs: Substs) -> Ty {
        let ty = subst(&mut self.cx.interner, tail, substs);
        let ty = self.erase_regions(ty);
        self.solver().normalize(ty, 0).0
    }

    /// The type a struct or tuple ends in, through their last fields.
    pub fn struct_tail(&mut self, ty: Ty) -> Ty {
        let mut ty = ty;
        for _ in 0..TAIL_LIMIT {
            let next = match self.kind(ty) {
                TyKind::Adt(AdtId::Struct(id), substs) => {
                    let Some(&last) = self.cx.items.fields[&FieldOwner::Struct(id)].last() else {
                        return ty;
                    };
                    let last = subst(&mut self.cx.interner, last, substs);
                    self.erase_regions(last)
                }
                TyKind::Tuple(list) => match self.cx.interner.tys(list).last() {
                    Some(&last) => last,
                    None => return ty,
                },
                _ => return ty,
            };
            ty = next;
        }
        ty
    }
}

/// Collects the indices of the type and const parameters `ty` mentions.
fn params_in(interner: &mut Interner, ty: Ty, found: &mut Vec<u32>) {
    struct Collect<'a> {
        interner: &'a mut Interner,
        found: &'a mut Vec<u32>,
    }
    impl TyFolder for Collect<'_> {
        fn interner(&mut self) -> &mut Interner {
            self.interner
        }
        fn fold_ty(&mut self, ty: Ty) -> Ty {
            if let TyKind::Param(ParamIndex(index)) = self.interner.kind(ty) {
                self.found.push(*index);
            }
            super_fold_ty(self, ty)
        }
        fn fold_const(&mut self, value: Const) -> Const {
            if let Const::Param(ParamIndex(index)) = value {
                self.found.push(index);
            }
            value
        }
    }
    Collect { interner, found }.fold_ty(ty);
}
