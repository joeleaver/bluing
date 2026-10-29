//! Values built and stored into places, as rustc's `codegen_rvalue` does
//! (`rustc_codegen_ssa/src/mir/rvalue.rs`): an aggregate field by field
//! into its place, then its variant's tag (`set_discr`); `[x; N]` by
//! filling memory when every byte is one value, else by a loop storing
//! the element; anything else as its value. An aggregate of a scalar or
//! pair layout is also built as values (rustc's `OperandRefBuilder`), each
//! field's values where its offset puts them.

use bluing_mir::interpret::{ConstOperand, Scalar as Value};
use bluing_mir::mir::{AggregateKind, Operand, Rvalue};
use bluing_ty::layout::{BackendRepr, FieldsShape, Integer, Layout, Primitive, Scalar};
use bluing_ty::ty::Ty;

use super::Unsupported;
use super::analyze::{is_operand_layout, layout_of, variant_index};
use super::enums::Uninhabited;
use super::function::{FunctionCx, scalars_of};
use super::place::{PlaceRef, restrict};
use super::rvalue::Int;
use crate::abi::{ValType, primitive_vals};
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

impl FunctionCx<'_, '_, '_> {
    /// Stores the value of `rvalue` into `dst`, which is not zero-sized.
    pub(super) fn store_rvalue(
        &mut self,
        dst: &PlaceRef,
        rvalue: &Rvalue,
    ) -> Result<(), Unsupported> {
        match rvalue {
            Rvalue::Use(operand, _) => self.store_operand(dst, operand),
            Rvalue::Repeat(elem, _) => self.store_repeat(dst, elem),
            Rvalue::Aggregate(kind, operands) => self.store_aggregate(dst, kind, operands),
            _ => {
                self.push_rvalue(rvalue)?;
                self.store(dst);
                Ok(())
            }
        }
    }

    /// Stores the value of `operand` into `dst`: its values, or a copy of
    /// the place in memory it is.
    fn store_operand(&mut self, dst: &PlaceRef, operand: &Operand) -> Result<(), Unsupported> {
        if dst.layout.is_zst() {
            return Ok(());
        }
        if is_operand_layout(&dst.layout) {
            self.push_operand(operand)?;
            self.store(dst);
        } else {
            let src = self.memory_operand(operand)?;
            self.copy(dst, &src);
        }
        Ok(())
    }

    /// The place of the field at `offset` of `place`, of type `ty`
    /// (monomorphic).
    fn field_at(&mut self, place: &PlaceRef, offset: u64, ty: Ty) -> PlaceRef {
        let layout = layout_of(self.ev, ty, self.substs);
        PlaceRef {
            meta: None,
            base: place.base,
            offset: place.offset + offset,
            ty,
            align: restrict(place.align, offset),
            layout,
        }
    }

    /// Stores an aggregate of `kind` from `operands` into `dst`: each
    /// field that has data, then the variant's tag.
    fn store_aggregate(
        &mut self,
        dst: &PlaceRef,
        kind: &AggregateKind,
        operands: &[Operand],
    ) -> Result<(), Unsupported> {
        let variant = aggregate_variant(self, kind);
        let variant_layout = self.variant_layout(dst.ty, &dst.layout, variant);
        for (index, operand) in operands.iter().enumerate() {
            let ty = self.operand_ty(operand);
            let offset = variant_layout.fields.offset(index);
            let field = self.field_at(dst, offset, ty);
            self.store_operand(&field, operand)?;
        }
        self.set_discr(dst, variant);
        Ok(())
    }

    /// Stores `[elem; N]` into `dst`, which is not zero-sized: by filling
    /// memory with a byte when the element is a constant integer whose
    /// bytes are all one value or is a byte, else element by element.
    fn store_repeat(&mut self, dst: &PlaceRef, elem: &Operand) -> Result<(), Unsupported> {
        let FieldsShape::Array { stride, count } = dst.layout.fields else {
            unreachable!("`[x; N]` is an array")
        };
        let elem_ty = self.operand_ty(elem);
        let elem_layout = layout_of(self.ev, elem_ty, self.substs);
        if let BackendRepr::Scalar(scalar) = elem_layout.backend_repr {
            if let Some(byte) = self.repeated_byte(elem, scalar.primitive(), stride) {
                self.push_address(dst);
                self.code.push(Instr::I32Const(i32::from(byte)));
                self.fill(dst.layout.size);
                return Ok(());
            }
            if let Primitive::Int(Integer::I8, _) = scalar.primitive() {
                self.push_address(dst);
                self.push_operand(elem)?;
                self.fill(dst.layout.size);
                return Ok(());
            }
        }
        // The element once, then each element's place in turn.
        let value = if is_operand_layout(&elem_layout) {
            self.push_operand(elem)?;
            let locals: Vec<u32> = (scalars_of(&elem_layout).iter())
                .flat_map(|scalar| primitive_vals(scalar.primitive()))
                .map(|ty| self.new_local(ty))
                .collect();
            for &local in locals.iter().rev() {
                self.code.push(Instr::LocalSet(local));
            }
            Ok(locals)
        } else {
            Err(self.memory_operand(elem)?)
        };
        let at = self.new_local(ValType::I32);
        let end = self.new_local(ValType::I32);
        self.push_address(dst);
        self.code.push(Instr::LocalTee(at));
        let size = i32::try_from(stride * count).expect("an array fits wasm32");
        self.code.extend([
            Instr::I32Const(size),
            Instr::Num(Num::I32Add),
            Instr::LocalSet(end),
            Instr::Block(BlockType::Empty),
            Instr::Loop(BlockType::Empty),
            Instr::LocalGet(at),
            Instr::LocalGet(end),
            Instr::Num(Num::I32Eq),
            Instr::BrIf(1),
        ]);
        let place = PlaceRef {
            meta: None,
            base: at,
            offset: 0,
            ty: elem_ty,
            align: restrict(dst.align, stride),
            layout: elem_layout,
        };
        match value {
            Ok(locals) => {
                for local in locals {
                    self.code.push(Instr::LocalGet(local));
                }
                self.store(&place);
            }
            Err(src) => self.copy(&place, &src),
        }
        self.code.extend([
            Instr::LocalGet(at),
            Instr::I32Const(stride as i32),
            Instr::Num(Num::I32Add),
            Instr::LocalSet(at),
            Instr::Br(0),
            Instr::End,
            Instr::End,
        ]);
        Ok(())
    }

    /// The byte every byte of `elem` is, if it is a constant integer
    /// (`bool` and `char` among them) of `size` bytes whose bytes are all
    /// one value.
    fn repeated_byte(&mut self, elem: &Operand, primitive: Primitive, size: u64) -> Option<u8> {
        let Operand::Constant(constant) = elem else {
            return None;
        };
        if !matches!(primitive, Primitive::Int(..)) {
            return None;
        }
        let value = (self.ev.eval_mir_constant(constant, self.substs))
            .expect("collection evaluated the constants of the code it collected");
        let ConstOperand::Scalars(values) = value else {
            return None;
        };
        let [Some(Value::Int { bits, .. })] = values[..] else {
            return None;
        };
        let bytes = &bits.to_le_bytes()[..size as usize];
        bytes
            .iter()
            .all(|&byte| byte == bytes[0])
            .then_some(bytes[0])
    }

    /// Fills `size` bytes at the address under the fill byte on the stack
    /// with it.
    fn fill(&mut self, size: u64) {
        let size = i32::try_from(size).expect("a value fits wasm32");
        self.code.push(Instr::I32Const(size));
        self.code.push(Instr::MemoryFill);
    }

    /// Pushes the values of an aggregate of `kind` from `operands`, of type
    /// `ty` and a scalar or pair layout `layout` (rustc's
    /// `OperandRefBuilder`): each field's values where its offset in the
    /// variant puts them, then the tag; a value no field or tag sets (an
    /// enum's payload of another variant) is any value.
    pub(super) fn push_aggregate(
        &mut self,
        kind: &AggregateKind,
        operands: &[Operand],
        ty: Ty,
        layout: &Layout,
    ) -> Result<(), Unsupported> {
        let variant = aggregate_variant(self, kind);
        let variant_layout = self.variant_layout(ty, layout, variant);
        let scalars = scalars_of(layout);
        // The wasm locals holding each of the layout's scalars once set,
        // and the primitive of the value they hold.
        let mut parts: Vec<Option<(Vec<u32>, Primitive)>> = vec![None; scalars.len()];
        for (index, operand) in operands.iter().enumerate() {
            let field_ty = self.operand_ty(operand);
            let field = layout_of(self.ev, field_ty, self.substs);
            if field.is_zst() {
                continue;
            }
            let is_zero_offset = variant_layout.fields.offset(index) == 0;
            // The scalars of the layout the field's values are.
            let targets: Vec<usize> = match (field.backend_repr, scalars.len()) {
                (BackendRepr::Scalar(_), 1) if is_zero_offset => vec![0],
                (BackendRepr::Scalar(_), 2) => vec![usize::from(!is_zero_offset)],
                (BackendRepr::ScalarPair(..), 2) => vec![0, 1],
                _ => unreachable!("a field of {layout:?} is {field:?}"),
            };
            self.push_operand(operand)?;
            let mut locals = Vec::new();
            for (&target, scalar) in targets.iter().zip(&scalars_of(&field)) {
                let part: Vec<u32> = (primitive_vals(scalar.primitive()).into_iter())
                    .map(|ty| self.new_local(ty))
                    .collect();
                locals.push((target, part, scalar.primitive()));
            }
            for (_, part, _) in locals.iter().rev() {
                for &local in part.iter().rev() {
                    self.code.push(Instr::LocalSet(local));
                }
            }
            for (target, part, primitive) in locals {
                assert!(parts[target].is_none(), "each scalar is set once");
                parts[target] = Some((part, primitive));
            }
        }
        let tag = match self.tag_value(ty, layout, variant) {
            Err(Uninhabited) => {
                // Code that cannot run: it aborts, with any values after.
                self.code.push(Instr::Unreachable);
                self.push_poison(layout);
                return Ok(());
            }
            Ok(tag) => tag,
        };
        if let Some(tag) = tag {
            self.push_tag(&tag);
            let part: Vec<u32> = (primitive_vals(tag.scalar.primitive()).into_iter())
                .map(|ty| self.new_local(ty))
                .collect();
            for &local in part.iter().rev() {
                self.code.push(Instr::LocalSet(local));
            }
            let target = usize::from(layout.fields.offset(tag.field) != 0);
            assert!(parts[target].is_none(), "the tag is where no field is");
            parts[target] = Some((part, tag.scalar.primitive()));
        }
        for (part, scalar) in parts.into_iter().zip(scalars) {
            match part {
                Some((locals, from)) => {
                    for local in locals {
                        self.code.push(Instr::LocalGet(local));
                    }
                    self.transmute_scalar(from, scalar.primitive());
                }
                None => {
                    assert!(
                        matches!(scalar, Scalar::Union { .. }),
                        "only a scalar some variant leaves unset is unset"
                    );
                    self.push_poison_scalar(scalar);
                }
            }
        }
        Ok(())
    }

    /// Makes the value on the stack, of primitive `from`, one of `to`, the
    /// same size (rustc's `transmute_scalar`): a narrow integer is held
    /// extended, as `to`'s signedness says.
    fn transmute_scalar(&mut self, from: Primitive, to: Primitive) {
        assert_eq!(
            primitive_vals(from),
            primitive_vals(to),
            "a field's scalar is held as the aggregate's"
        );
        if let (Primitive::Int(size, from_signed), Primitive::Int(_, to_signed)) = (from, to)
            && size.size() < 4
            && from_signed != to_signed
        {
            self.extend_narrow(Int {
                size: size.size(),
                signed: to_signed,
            });
        }
    }
}

/// The index of the variant an aggregate of `kind` is.
fn aggregate_variant(fx: &FunctionCx<'_, '_, '_>, kind: &AggregateKind) -> u32 {
    match kind {
        AggregateKind::Adt {
            variant: Some(variant),
            ..
        } => variant_index(fx.ev, *variant),
        _ => 0,
    }
}
