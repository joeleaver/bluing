//! Valtrees: a constant's value as a tree of scalars, as rustc's
//! `const_eval/valtrees.rs` makes it for the type system and for
//! patterns. A scalar is a leaf; a reference is its pointee's tree; a
//! string, slice, array, tuple or struct is a branch of its elements or
//! fields, and an enum is a branch of its variant's index and fields.

use bluing_base::{Code, Diagnostic};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{ConstId, VariantId};
use bluing_ty::ty::{AdtId, Substs, Ty, TyKind};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::place::Place;
use super::value::Immediate;
use super::{ConstValue, Evaluator, place_in_global};

/// rustc forbids valtrees of more nodes than this.
const VALTREE_MAX_NODES: usize = 100_000;

/// A constant's value as a tree (rustc's `ty::ValTree`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValTree {
    /// The bits of a `bool`, `char`, integer or float, as its type's size.
    Leaf(u128),
    /// The elements or fields of an aggregate; empty for a zero-sized
    /// value.
    Branch(Vec<ValTree>),
}

impl ValTree {
    pub fn to_leaf(&self) -> u128 {
        match self {
            ValTree::Leaf(bits) => *bits,
            ValTree::Branch(_) => unreachable!("a scalar's valtree is a leaf"),
        }
    }

    pub fn to_branch(&self) -> &[ValTree] {
        match self {
            ValTree::Branch(branches) => branches,
            ValTree::Leaf(_) => unreachable!("an aggregate's valtree is a branch"),
        }
    }
}

/// Why a constant has no valtree.
enum ValTreeError {
    /// A value of this type cannot be one: a raw or function pointer
    /// (rustc's `NonSupportedType`).
    NonSupportedType(Ty),
    /// It has more than [`VALTREE_MAX_NODES`] nodes.
    NodesOverflow,
    /// Reading the value failed.
    Eval(EvalError),
}

impl From<EvalError> for ValTreeError {
    fn from(error: EvalError) -> Self {
        ValTreeError::Eval(error)
    }
}

impl Evaluator<'_, '_> {
    /// Constant `id` for `substs` evaluated to a valtree (rustc's
    /// `const_eval_resolve_for_typeck`), in this evaluator's environment:
    /// `Ok(Err(ty))` if a value of type `ty` in it cannot be in one.
    /// Errors evaluating it were reported, but [`EvalError::TooGeneric`];
    /// `range` is where the valtree was needed, for its own errors.
    pub fn eval_const_valtree(
        &mut self,
        id: ConstId,
        substs: Substs,
        range: (bluing_base::FileId, bluing_base::TextRange),
    ) -> EvalResult<Result<ValTree, Ty>> {
        let value = self.eval_const(id, substs)?;
        match Interp::new(self).const_to_valtree(value) {
            Ok(valtree) => Ok(Ok(valtree)),
            Err(ValTreeError::NonSupportedType(ty)) => Ok(Err(ty)),
            Err(ValTreeError::NodesOverflow) => {
                let name = self.cx.hir.consts[id]
                    .name
                    .as_ref()
                    .map_or("_".to_owned(), ToString::to_string);
                let message = format!("maximum number of nodes exceeded in constant {name}");
                let (file, range) = range;
                (self.q.diagnostics).push(Diagnostic::new(file, range, Code::ConstEval, message));
                Err(EvalError::ErroneousConstant)
            }
            Err(ValTreeError::Eval(error)) => {
                unreachable!("reading an interned, valid constant failed: {error}")
            }
        }
    }
}

impl Interp<'_, '_, '_> {
    fn const_to_valtree(&mut self, value: ConstValue) -> Result<ValTree, ValTreeError> {
        let layout = self.layout_of(value.ty)?;
        let place = place_in_global(value.alloc, value.ty, layout);
        let mut nodes = 0;
        self.const_to_valtree_inner(&place, &mut nodes)
    }

    fn const_to_valtree_inner(
        &mut self,
        place: &Place,
        nodes: &mut usize,
    ) -> Result<ValTree, ValTreeError> {
        if *nodes >= VALTREE_MAX_NODES {
            return Err(ValTreeError::NodesOverflow);
        }
        let ty = place.ty;
        match self.ev.cx.interner.kind(ty).clone() {
            TyKind::FnDef(..) => {
                *nodes += 1;
                Ok(ValTree::Branch(Vec::new()))
            }
            TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Char => {
                let scalar = match self.read_immediate_from(place)? {
                    Immediate::Scalar(scalar) => scalar,
                    other => unreachable!("a scalar's value is {other:?}"),
                };
                *nodes += 1;
                Ok(ValTree::Leaf(self.scalar_to_bits(scalar)?))
            }
            TyKind::RawPtr(..) => {
                // Only a thin pointer that is an integer can be compared
                // at compile time.
                match self.read_immediate_from(place)? {
                    Immediate::Scalar(scalar) => match self.scalar_to_bits(scalar) {
                        Ok(bits) => Ok(ValTree::Leaf(bits)),
                        Err(_) => Err(ValTreeError::NonSupportedType(ty)),
                    },
                    _ => Err(ValTreeError::NonSupportedType(ty)),
                }
            }
            TyKind::FnPtr(..) => Err(ValTreeError::NonSupportedType(ty)),
            TyKind::Ref(..) => {
                let pointer = self.read_immediate_from(place)?;
                let pointee = self.deref_value(&ty, pointer)?;
                self.const_to_valtree_inner(&pointee, nodes)
            }
            TyKind::Str | TyKind::Slice(_) | TyKind::Array(..) => {
                let len = self.len_of(place)?;
                let mut elements = Vec::with_capacity(len as usize);
                for index in 0..len {
                    let element = self.index(place, index)?;
                    elements.push(self.const_to_valtree_inner(&element, nodes)?);
                }
                Ok(ValTree::Branch(elements))
            }
            TyKind::Tuple(list) => {
                let tys = self.ev.cx.interner.tys(list).to_vec();
                self.branches(place, &tys, None, nodes)
            }
            TyKind::Adt(AdtId::Struct(id), substs) => {
                let tys = self.owner_field_tys(FieldOwner::Struct(id), substs);
                self.branches(place, &tys, None, nodes)
            }
            TyKind::Adt(AdtId::Enum(id), substs) => {
                let index = self.read_discriminant(place)?;
                let variant = self.ev.cx.hir.enums[id].variants[index as usize];
                let tys = self.owner_field_tys(FieldOwner::Variant(variant), substs);
                self.branches(place, &tys, Some((variant, index)), nodes)
            }
            _ => Err(ValTreeError::NonSupportedType(ty)),
        }
    }

    /// The fields of `place` (of `variant`, with its index, for an enum),
    /// whose types are `tys`, as a branch.
    fn branches(
        &mut self,
        place: &Place,
        tys: &[Ty],
        variant: Option<(VariantId, u32)>,
        nodes: &mut usize,
    ) -> Result<ValTree, ValTreeError> {
        let place = match variant {
            Some((variant, _)) => self.downcast(place, variant),
            None => place.clone(),
        };
        let mut branches = Vec::with_capacity(tys.len() + usize::from(variant.is_some()));
        // An enum's variant index comes first, to tell the variant again.
        if let Some((_, index)) = variant {
            branches.push(ValTree::Leaf(u128::from(index)));
        }
        for (index, &ty) in tys.iter().enumerate() {
            let field = self.field(&place, index, ty)?;
            branches.push(self.const_to_valtree_inner(&field, nodes)?);
        }
        if branches.is_empty() {
            *nodes += 1;
        }
        Ok(ValTree::Branch(branches))
    }
}
