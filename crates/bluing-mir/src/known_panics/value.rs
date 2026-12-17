//! The values the known-panics lint propagates, as rustc's: an immediate,
//! an aggregate of values by field (the variant it is, for an enum), or
//! nothing known; and how constants and rvalues evaluate to them, with
//! the interpreter's operations.

use bluing_ty::layout::BackendRepr;
use bluing_ty::ty::{AdtId, Const, IntTy, Ty, TyKind};

use super::ConstPropagator;
use super::can_const_prop::ConstPropMode;
use crate::interpret::{Immediate, Op, Pointer, Provenance, Scalar};
use crate::mir::{
    AggregateKind, CastKind, ConstDef, Constant, ConstantValue, Operand, Place, PlaceElem, Rvalue,
};

#[derive(Clone, Debug)]
pub enum Value {
    Immediate(Immediate, Ty),
    Aggregate {
        /// The variant's index (0 for what is not an enum).
        variant: u32,
        fields: Vec<Value>,
    },
    Uninit,
}

impl Value {
    pub fn immediate(&self) -> Option<(Immediate, Ty)> {
        match self {
            Value::Immediate(imm, ty) => Some((*imm, *ty)),
            _ => None,
        }
    }

    /// The part of the value a place mutates, made an aggregate if it was
    /// nothing known (so a field can be assigned).
    fn project_mut(&mut self, projection: &[PlaceElem]) -> Option<&mut Value> {
        let mut this = self;
        for elem in projection {
            let PlaceElem::Field(index, _) = *elem else {
                return None;
            };
            if let Value::Uninit = this {
                *this = Value::Aggregate {
                    variant: 0,
                    fields: Vec::new(),
                };
            }
            let Value::Aggregate { fields, .. } = this else {
                return None;
            };
            if fields.len() <= index {
                fields.resize(index + 1, Value::Uninit);
            }
            this = &mut fields[index];
        }
        Some(this)
    }
}

impl ConstPropagator<'_, '_, '_, '_> {
    /// The value known for `place`.
    pub(super) fn get_const(&mut self, place: &Place) -> Option<Value> {
        let mut this = self.locals[place.local.index()].clone();
        for elem in &place.projection {
            let Value::Aggregate { fields, .. } = this else {
                return None;
            };
            let index = match *elem {
                PlaceElem::Field(index, _) => index,
                PlaceElem::Index(local) => {
                    let (imm, ty) = self.get_const(&Place::local(local))?.immediate()?;
                    let op = self.op(imm, ty)?;
                    let scalar = self.interp.read_scalar(&op).ok()?;
                    usize::try_from(self.interp.scalar_to_u64(scalar).ok()?).ok()?
                }
                PlaceElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => usize::try_from(offset).ok()?,
                _ => return None,
            };
            this = fields.get(index).cloned().unwrap_or(Value::Uninit);
        }
        Some(this)
    }

    /// Forgets what is known of `local`.
    pub(super) fn remove_const(&mut self, local: crate::mir::Local) {
        self.locals[local.index()] = Value::Uninit;
        self.written_only_inside_own_block
            .retain(|&written| written != local);
    }

    fn access_mut(&mut self, place: &Place) -> Option<&mut Value> {
        match self.can_const_prop[place.local.index()] {
            ConstPropMode::NoPropagation => return None,
            ConstPropMode::OnlyInsideOwnBlock => {
                if !self.written_only_inside_own_block.contains(&place.local) {
                    self.written_only_inside_own_block.push(place.local);
                }
            }
            ConstPropMode::FullConstProp => {}
        }
        self.locals[place.local.index()].project_mut(&place.projection)
    }

    pub(super) fn op(&mut self, imm: Immediate, ty: Ty) -> Option<Op> {
        let layout = self.interp.layout_of(ty).ok()?;
        Some(Op::Imm(imm, ty, layout))
    }

    /// The value of `constant`, if it does not depend on generic parameters
    /// and is an immediate (as rustc's constants of scalar layout are; a
    /// constant item's other values are in memory).
    pub(super) fn eval_constant(&mut self, constant: &Constant) -> Option<(Immediate, Ty)> {
        if self.constant_has_param(constant) {
            return None;
        }
        let ty = constant.ty;
        let layout = self.interp.layout_of(ty).ok()?;
        let in_memory = |this: &mut Self, alloc| {
            if layout.size == 0 {
                return Some(Immediate::Uninit);
            }
            let BackendRepr::Scalar(_) = layout.backend_repr else {
                return None;
            };
            let place = crate::interpret::place_in_global(alloc, ty, layout.clone());
            this.interp.read_immediate(&Op::Place(place)).ok()
        };
        let imm = match &constant.value {
            &ConstantValue::Scalar(bits) => Immediate::Scalar(Scalar::from_uint(bits, layout.size)),
            ConstantValue::ZeroSized => Immediate::Uninit,
            ConstantValue::Str(text) => {
                let len = text.len() as u128;
                let mut ptr = self.interp.global_bytes(text.as_bytes().to_vec());
                ptr.provenance = ptr.provenance.map(Provenance::as_immutable);
                Immediate::ScalarPair(Scalar::Ptr(ptr), Scalar::from_uint(len, 4))
            }
            ConstantValue::ByteStr(bytes) => {
                Immediate::Scalar(Scalar::Ptr(self.interp.global_bytes(bytes.clone())))
            }
            &ConstantValue::StaticRef(id) => {
                let alloc = self.interp.ev.q.eval.globals.static_alloc(id);
                Immediate::Scalar(Scalar::Ptr(Pointer::new(Provenance::new(alloc), 0)))
            }
            &ConstantValue::Unevaluated {
                def: ConstDef::Item(id),
                substs,
            } => {
                let value = self.interp.ev.eval_const(id, substs).ok()?;
                in_memory(self, value.alloc)?
            }
            &ConstantValue::Unevaluated {
                def: ConstDef::Anon(id),
                ..
            } => {
                let bits = self.interp.ev.eval_anon_bits(id).ok()?;
                Immediate::Scalar(Scalar::from_uint(bits, layout.size))
            }
            &ConstantValue::Promoted {
                owner,
                index,
                substs,
            } => {
                let value = self.interp.ev.eval_promoted(owner, index, substs).ok()?;
                in_memory(self, value.alloc)?
            }
            // An array's length (a parameter's has been ruled out).
            &ConstantValue::Ty(Const::Value(value)) => {
                Immediate::Scalar(Scalar::from_uint(value, layout.size))
            }
            ConstantValue::Ty(_) => return None,
        };
        Some((imm, ty))
    }

    pub(super) fn eval_operand(&mut self, operand: &Operand) -> Option<(Immediate, Ty)> {
        match operand {
            Operand::Constant(constant) => self.eval_constant(constant),
            Operand::Copy(place) | Operand::Move(place) => self.get_const(place)?.immediate(),
        }
    }

    /// Evaluates `rvalue` into `dest` (a local), if its value can be known.
    pub(super) fn eval_rvalue(&mut self, rvalue: &Rvalue, dest: &Place) -> Option<()> {
        if !dest.projection.is_empty() {
            return None;
        }
        let dest_ty = self.body.local(dest.local).ty;
        self.interp.layout_of(dest_ty).ok()?;
        let value = match rvalue {
            Rvalue::Use(operand, _) => {
                let (imm, ty) = self.eval_operand(operand)?;
                Value::Immediate(imm, ty)
            }
            Rvalue::CopyForDeref(place) => {
                let (imm, ty) = self.get_const(place)?.immediate()?;
                Value::Immediate(imm, ty)
            }
            Rvalue::BinaryOp(op, operands) => {
                let (left, left_ty) = self.eval_operand(&operands.0)?;
                let left = self.op(left, left_ty)?;
                let (right, right_ty) = self.eval_operand(&operands.1)?;
                let right = self.op(right, right_ty)?;
                match self.interp.binary_op(*op, &left, &right).ok()? {
                    // A result with whether it overflowed.
                    Immediate::ScalarPair(value, overflowed) => {
                        let bool = self.interp.ev.cx.interner.intern(TyKind::Bool);
                        Value::Aggregate {
                            variant: 0,
                            fields: vec![
                                Value::Immediate(Immediate::Scalar(value), left_ty),
                                Value::Immediate(Immediate::Scalar(overflowed), bool),
                            ],
                        }
                    }
                    imm => Value::Immediate(imm, dest_ty),
                }
            }
            Rvalue::UnaryOp(op, operand) => {
                let (imm, ty) = self.eval_operand(operand)?;
                let op_value = self.op(imm, ty)?;
                Value::Immediate(self.interp.unary_op(*op, &op_value).ok()?, dest_ty)
            }
            Rvalue::Aggregate(kind, operands) => {
                let fields = (operands.iter())
                    .map(|operand| match self.eval_operand(operand) {
                        Some((imm, ty)) => Value::Immediate(imm, ty),
                        None => Value::Uninit,
                    })
                    .collect();
                let variant = match **kind {
                    AggregateKind::Adt {
                        adt: AdtId::Enum(id),
                        variant: Some(variant),
                        ..
                    } => self.variant_index(id, variant),
                    _ => 0,
                };
                Value::Aggregate { variant, fields }
            }
            Rvalue::Cast(
                kind @ (CastKind::IntToInt
                | CastKind::IntToFloat
                | CastKind::FloatToInt
                | CastKind::FloatToFloat),
                operand,
                ty,
            ) => {
                let (imm, from) = self.eval_operand(operand)?;
                let op_value = self.op(imm, from)?;
                let scalar = self.interp.numeric_cast(&op_value, *kind, *ty).ok()?;
                Value::Immediate(Immediate::Scalar(scalar), *ty)
            }
            // rustc's `Transmute | Subtype`: the same immediate, of a
            // scalar or pair layout.
            Rvalue::Cast(CastKind::Subtype, operand, ty) => {
                let (imm, from) = self.eval_operand(operand)?;
                let from_repr = self.interp.layout_of(from).ok()?.backend_repr;
                let to_repr = self.interp.layout_of(*ty).ok()?.backend_repr;
                match (from_repr, to_repr) {
                    (BackendRepr::Scalar(_), BackendRepr::Scalar(_))
                    | (BackendRepr::ScalarPair(..), BackendRepr::ScalarPair(..)) => {}
                    _ => return None,
                }
                Value::Immediate(imm, *ty)
            }
            Rvalue::Discriminant(place) => {
                let variant = match self.get_const(place)? {
                    Value::Immediate(imm, ty) => {
                        // Read as the interpreter reads it, from memory.
                        let op_value = self.op(imm, ty)?;
                        let memory = self.interp.allocate(ty).ok()?;
                        self.interp.copy_op(&op_value, &memory).ok()?;
                        self.interp.read_discriminant(&memory).ok()?
                    }
                    Value::Aggregate { variant, .. } => variant,
                    Value::Uninit => return None,
                };
                let ty = place
                    .ty(&self.body.local_decls, &mut self.interp.ev.cx.interner)
                    .ty;
                let TyKind::Adt(AdtId::Enum(id), _) = *self.interp.ev.cx.interner.kind(ty) else {
                    unreachable!("the discriminant of an enum");
                };
                let variant = self.interp.ev.cx.hir.enums[id].variants[variant as usize];
                let ev = &mut *self.interp.ev;
                let discriminant = ev.cx.discriminant_for_variant(ev.q, variant);
                let isize = self.interp.ev.cx.interner.intern(TyKind::Int(IntTy::Isize));
                Value::Immediate(Immediate::Scalar(Scalar::from_int(discriminant, 4)), isize)
            }
            Rvalue::Repeat(..) | Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Cast(..) => {
                return None;
            }
        };
        *self.access_mut(dest)? = value;
        Some(())
    }

    fn variant_index(&self, id: bluing_hir::EnumId, variant: bluing_hir::VariantId) -> u32 {
        let variants = &self.interp.ev.cx.hir.enums[id].variants;
        variants
            .iter()
            .position(|&v| v == variant)
            .expect("a variant of its enum") as u32
    }
}
