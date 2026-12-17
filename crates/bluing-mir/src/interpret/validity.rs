//! Checking that a constant's or static's final value is valid for its
//! type, as rustc's `interpret/validity.rs` does at compile time: scalars
//! are initialized and in range, enums have a valid tag, references are
//! aligned, not null and point to live memory, and what references point
//! to is valid too (but for other statics). An error names where in the
//! value it is (`.field[3].<deref>`).

use rustc_hash::FxHashSet;

use bluing_hir::hir::Fields;
use bluing_hir::resolve::FieldOwner;
use bluing_ty::layout::{FieldsShape, Integer, Primitive, Variants};
use bluing_ty::ty::{AdtId, IntTy, Mutability, Substs, Ty, TyKind, UintTy};

use super::discriminant::scalar_hex;
use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::memory::{GlobalAlloc, POINTER_SIZE};
use super::place::Place;
use super::value::{Immediate, Pointer, Scalar};

/// What is validated: rustc's compile-time validation modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Const,
    Static { is_mut: bool },
    Promoted,
}

/// The largest size of a value on wasm32: `isize::MAX`.
const MAX_SIZE: u64 = i32::MAX as u64;

struct Validator {
    mode: Mode,
    /// The type of the whole value, for messages.
    root_ty: String,
    path: String,
    /// The places references point to, still to validate, with their
    /// paths.
    todo: Vec<(Place, String)>,
    seen: FxHashSet<(Pointer, Option<u64>, Ty)>,
}

impl Validator {
    fn error(&self, message: impl Into<String>) -> EvalError {
        EvalError::Validity {
            ty: self.root_ty.clone(),
            path: self.path.clone(),
            message: message.into(),
        }
    }

    fn track(&mut self, place: Place) {
        if self.seen.insert((place.ptr, place.meta, place.ty)) {
            let path = format!("{}.<deref>", self.path);
            self.todo.push((place, path));
        }
    }
}

impl Interp<'_, '_, '_> {
    /// Checks that the value in `root` is valid, and what it points to.
    pub fn validate(&mut self, root: &Place, mode: Mode) -> EvalResult<()> {
        let mut v = Validator {
            mode,
            root_ty: self.ev.cx.display(root.ty, None),
            path: String::new(),
            todo: vec![(root.clone(), String::new())],
            seen: FxHashSet::from_iter([(root.ptr, root.meta, root.ty)]),
        };
        while let Some((place, path)) = v.todo.pop() {
            v.path = path;
            self.visit_value(&mut v, &place)?;
        }
        Ok(())
    }

    fn visit_value(&mut self, v: &mut Validator, place: &Place) -> EvalResult<()> {
        let kind = self.ev.cx.interner.kind(place.ty).clone();
        match kind {
            TyKind::Bool => {
                let scalar = self.read_valid_scalar(v, place, "a boolean")?;
                if !matches!(scalar, Scalar::Int { bits: 0 | 1, .. }) {
                    let hex = scalar_hex(scalar);
                    return Err(v.error(format!("encountered {hex}, but expected a boolean")));
                }
            }
            TyKind::Char => {
                let scalar = self.read_valid_scalar(v, place, "a unicode scalar value")?;
                let valid = matches!(scalar, Scalar::Int { bits, .. }
                    if char::from_u32(bits as u32).is_some());
                if !valid {
                    let hex = scalar_hex(scalar);
                    return Err(v.error(format!(
                        "encountered {hex}, but expected a valid unicode scalar value (in \
                         `0..=0x10FFFF` but not in `0xD800..=0xDFFF`)"
                    )));
                }
            }
            TyKind::Int(_) | TyKind::Uint(_) => self.read_int(v, place, "an integer")?,
            TyKind::Float(_) => self.read_int(v, place, "a floating point number")?,
            TyKind::RawPtr(..) => {
                let imm = self.read_valid_immediate(v, place, "a raw pointer")?;
                // A slice's length is an integer.
                if let Immediate::ScalarPair(_, Scalar::Ptr(_)) = imm {
                    return Err(EvalError::PointerAsInt);
                }
            }
            TyKind::Ref(_, pointee, mutability) => {
                self.check_reference(v, place, pointee, mutability)?
            }
            TyKind::FnPtr(_) => {
                let scalar = self.read_valid_scalar(v, place, "a function pointer")?;
                let ptr = scalar.to_pointer();
                let is_fn = ptr.offset == 0
                    && ptr.provenance.is_some_and(|provenance| {
                        matches!(
                            self.ev.q.eval.globals.allocs.get(&provenance.alloc),
                            Some(GlobalAlloc::Function { .. })
                        )
                    });
                if !is_fn {
                    return Err(v.error(format!(
                        "encountered {ptr}, but expected a function pointer"
                    )));
                }
            }
            TyKind::Never => {
                return Err(v.error("encountered a value of the never type `!`"));
            }
            TyKind::FnDef(..) => {}
            TyKind::Str => self.check_bytes(v, place, 1, "a string")?,
            TyKind::Array(element, _) | TyKind::Slice(element)
                if matches!(
                    self.ev.cx.interner.kind(element),
                    TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
                ) =>
            {
                let expected = match self.ev.cx.interner.kind(element) {
                    TyKind::Float(_) => "a floating point number",
                    _ => "an integer",
                };
                let size = self.layout_of(element)?.size;
                self.check_bytes(v, place, size, expected)?;
            }
            TyKind::Array(element, _) | TyKind::Slice(element)
                if self.layout_of(element)?.is_zst() =>
            {
                // Every element is the same value.
                if self.len_of(place)? > 0 {
                    let first = self.index(place, 0)?;
                    self.with_elem(v, "[0]".to_owned(), |this, v| this.visit_value(v, &first))?;
                }
            }
            _ => self.walk_value(v, place)?,
        }
        Ok(())
    }

    /// Visits the fields of an aggregate, then its variant's.
    fn walk_value(&mut self, v: &mut Validator, place: &Place) -> EvalResult<()> {
        match &place.layout.fields {
            FieldsShape::Primitive | FieldsShape::Union(_) => {}
            FieldsShape::Arbitrary { .. } => {
                let field_tys = self.field_tys(place);
                for index in place.layout.fields.by_increasing_offset() {
                    let field = self.field(place, index, field_tys[index])?;
                    let elem = self.field_elem(place, index);
                    self.with_elem(v, elem, |this, v| this.visit_value(v, &field))?;
                }
            }
            FieldsShape::Array { .. } => {
                for index in 0..self.len_of(place)? {
                    let element = self.index(place, index)?;
                    self.with_elem(v, format!("[{index}]"), |this, v| {
                        this.visit_value(v, &element)
                    })?;
                }
            }
        }
        match place.layout.variants {
            Variants::Multiple { .. } => {
                let index = self.with_elem(v, ".<enum-tag>".to_owned(), |this, v| {
                    this.read_discriminant(place).map_err(|error| match error {
                        EvalError::InvalidTag(tag) => {
                            v.error(format!("encountered {tag}, but expected a valid enum tag"))
                        }
                        EvalError::UninhabitedEnumVariantRead => {
                            v.error("encountered an uninhabited enum variant")
                        }
                        error => error,
                    })
                })?;
                let TyKind::Adt(AdtId::Enum(id), _) = *self.ev.cx.interner.kind(place.ty) else {
                    unreachable!("only enums have variants")
                };
                let variant_id = self.ev.cx.hir.enums[id].variants[index as usize];
                let name = self.ev.cx.hir.variants[variant_id].name.to_string();
                let inner = self.downcast(place, variant_id);
                self.with_elem(v, format!(".<enum-variant({name})>"), |this, v| {
                    this.visit_value(v, &inner)
                })?;
            }
            Variants::Single { .. } => {}
            Variants::Empty => {
                let ty = self.ev.cx.display(place.ty, None);
                return Err(v.error(format!("encountered a value of zero-variant enum `{ty}`")));
            }
        }
        Ok(())
    }

    fn with_elem<T>(
        &mut self,
        v: &mut Validator,
        elem: String,
        f: impl FnOnce(&mut Self, &mut Validator) -> EvalResult<T>,
    ) -> EvalResult<T> {
        let len = v.path.len();
        v.path.push_str(&elem);
        let result = f(self, v)?;
        v.path.truncate(len);
        Ok(result)
    }

    /// The types of the fields of `place`'s layout: of a struct or tuple,
    /// of the variant a single-variant enum is, or an enum's tag.
    fn field_tys(&mut self, place: &Place) -> Vec<Ty> {
        match self.ev.cx.interner.kind(place.ty).clone() {
            TyKind::Tuple(list) => self.ev.cx.interner.tys(list).to_vec(),
            TyKind::Adt(AdtId::Struct(id), substs) => {
                self.owner_field_tys(FieldOwner::Struct(id), substs)
            }
            TyKind::Adt(AdtId::Enum(id), substs) => match place.layout.variants {
                Variants::Single { index } => {
                    let variant = self.ev.cx.hir.enums[id].variants[index as usize];
                    self.owner_field_tys(FieldOwner::Variant(variant), substs)
                }
                Variants::Multiple { tag, .. } => vec![self.tag_ty(tag.primitive())],
                Variants::Empty => Vec::new(),
            },
            other => unreachable!("the fields of {other:?}"),
        }
    }

    pub(super) fn owner_field_tys(&mut self, owner: FieldOwner, substs: Substs) -> Vec<Ty> {
        (0..bluing_typeck::field_count(self.ev.cx.hir, owner))
            .map(|index| {
                self.ev
                    .env
                    .field_ty(self.ev.cx, self.ev.q, owner, index, substs)
            })
            .collect()
    }

    /// The type of a tag field, as rustc gives it: its integer type, or
    /// `*mut ()` for a pointer.
    fn tag_ty(&mut self, primitive: Primitive) -> Ty {
        let kind = match primitive {
            Primitive::Int(integer, signed) => {
                let (int, uint) = match integer {
                    Integer::I8 => (IntTy::I8, UintTy::U8),
                    Integer::I16 => (IntTy::I16, UintTy::U16),
                    Integer::I32 => (IntTy::I32, UintTy::U32),
                    Integer::I64 => (IntTy::I64, UintTy::U64),
                    Integer::I128 => (IntTy::I128, UintTy::U128),
                };
                if signed {
                    TyKind::Int(int)
                } else {
                    TyKind::Uint(uint)
                }
            }
            Primitive::Float(float) => TyKind::Float(float),
            Primitive::Pointer => {
                let unit = self.ev.cx.interner.unit();
                TyKind::RawPtr(unit, Mutability::Mut)
            }
        };
        self.ev.cx.interner.intern(kind)
    }

    /// How a path names field `index` of `place`.
    fn field_elem(&self, place: &Place, index: usize) -> String {
        let hir = self.ev.cx.hir;
        let fields = match *self.ev.cx.interner.kind(place.ty) {
            TyKind::Adt(_, _) if matches!(place.layout.variants, Variants::Multiple { .. }) => {
                return ".<enum-tag>".to_owned();
            }
            TyKind::Adt(AdtId::Struct(id), _) => &hir.structs[id].fields,
            TyKind::Adt(AdtId::Enum(id), _) => {
                let Variants::Single { index: variant } = place.layout.variants else {
                    unreachable!("an enum with fields has a variant")
                };
                &hir.variants[hir.enums[id].variants[variant as usize]].fields
            }
            _ => return format!(".{index}"),
        };
        match fields {
            Fields::Record(fields) | Fields::Tuple(fields) => format!(".{}", fields[index].name),
            Fields::Unit => unreachable!("a unit struct has no fields"),
        }
    }

    /// Reads `place` as an immediate; what makes that fail is the value's
    /// error.
    fn read_valid_immediate(
        &mut self,
        v: &Validator,
        place: &Place,
        expected: &str,
    ) -> EvalResult<Immediate> {
        self.read_immediate_from(place)
            .map_err(|error| match error {
                EvalError::Uninit { .. } | EvalError::UninitData => v.error(format!(
                    "encountered uninitialized memory, but expected {expected}"
                )),
                EvalError::PointerAsInt => {
                    v.error(format!("encountered a pointer, but expected {expected}"))
                }
                EvalError::PartialPointerRead => {
                    v.error("encountered a partial pointer or a mix of pointers")
                }
                error => error,
            })
    }

    fn read_valid_scalar(
        &mut self,
        v: &Validator,
        place: &Place,
        expected: &str,
    ) -> EvalResult<Scalar> {
        match self.read_valid_immediate(v, place, expected)? {
            Immediate::Scalar(scalar) => Ok(scalar),
            other => unreachable!("a scalar, not {other:?}"),
        }
    }

    /// Checks an integer or float is initialized bytes.
    fn read_int(&mut self, v: &Validator, place: &Place, expected: &str) -> EvalResult<()> {
        if let Scalar::Ptr(_) = self.read_valid_scalar(v, place, expected)? {
            return Err(v.error(format!("encountered a pointer, but expected {expected}")));
        }
        Ok(())
    }

    /// Checks the bytes of `place` (of elements of `element_size`) are
    /// initialized, without pointers.
    fn check_bytes(
        &mut self,
        v: &mut Validator,
        place: &Place,
        element_size: u64,
        expected: &str,
    ) -> EvalResult<()> {
        let size = self.size_of(place)?;
        let Some((alloc, offset)) = self.check_access(place.ptr, size, 1)? else {
            return Ok(());
        };
        let allocation = self.allocation(alloc)?;
        let uninit = (offset..offset + size).find(|&at| !allocation.init[at as usize]);
        let pointer = allocation
            .provenance
            .range(offset.saturating_sub(POINTER_SIZE - 1)..offset + size)
            .next()
            .map(|(&at, _)| at.max(offset));
        let (bad, message) = match (uninit, pointer) {
            (Some(uninit), Some(pointer)) if pointer < uninit => (pointer, "a pointer"),
            (Some(uninit), _) => (uninit, "uninitialized memory"),
            (None, Some(pointer)) => (pointer, "a pointer"),
            (None, None) => return Ok(()),
        };
        // The element where it is (but `str` has no elements).
        if !matches!(self.ev.cx.interner.kind(place.ty), TyKind::Str) {
            v.path
                .push_str(&format!("[{}]", (bad - offset) / element_size));
        }
        Err(v.error(format!("encountered {message}, but expected {expected}")))
    }

    /// Checks a reference to `pointee`, and tracks its pointee to check it
    /// too.
    fn check_reference(
        &mut self,
        v: &mut Validator,
        place: &Place,
        pointee: Ty,
        mutability: Mutability,
    ) -> EvalResult<()> {
        let imm = self.read_valid_immediate(v, place, "a reference")?;
        let target = self.deref_value(&place.ty, imm)?;
        let size = self.size_of(&target)?;
        if size > MAX_SIZE {
            return Err(v.error(
                "encountered invalid reference metadata: slice is bigger than largest supported \
                 object",
            ));
        }
        let ptr = target.ptr;
        let (alloc_align, mutable) = match ptr.provenance {
            None => {
                if ptr.offset == 0 {
                    return Err(v.error("encountered a null reference"));
                }
                if size > 0 {
                    return Err(v.error(format!(
                        "encountered a dangling reference ({ptr} has no provenance)"
                    )));
                }
                (None, false)
            }
            Some(provenance) => {
                let Some((alloc_size, align, mutable)) = self.alloc_info(provenance.alloc)? else {
                    let error = v.error("encountered a dangling reference (use-after-free)");
                    return Err(error);
                };
                if ptr
                    .offset
                    .checked_add(size)
                    .is_none_or(|end| end > alloc_size)
                {
                    return Err(v.error(
                        "encountered a dangling reference (going beyond the bounds of its \
                         allocation)",
                    ));
                }
                (Some(align), mutable)
            }
        };
        let required = target.layout.align;
        let offset_align = if ptr.offset == 0 {
            u64::MAX
        } else {
            1 << ptr.offset.trailing_zeros().min(31)
        };
        let has = alloc_align.map_or(offset_align, |align| align.min(offset_align));
        if has < required {
            return Err(v.error(format!(
                "encountered an unaligned reference (required {required} byte alignment but found \
                 {has})"
            )));
        }
        if target.layout.uninhabited {
            let ty = self.ev.cx.display(pointee, None);
            return Err(v.error(format!(
                "encountered a reference pointing to uninhabited type {ty}"
            )));
        }
        let Some(provenance) = ptr.provenance else {
            return Ok(());
        };
        let alloc = provenance.alloc;
        if !self.is_global(alloc) {
            // Interning stopped at a dangling pointer, which is reported.
            return Ok(());
        }
        let skip = match self.ev.q.eval.globals.static_of(alloc) {
            // Statics are checked on their own.
            Some(_) if matches!(v.mode, Mode::Static { .. } | Mode::Promoted) => true,
            Some(id) => self.ev.cx.hir.statics[id].is_mut,
            None => false,
        };
        if size != 0 && mutability == Mutability::Mut && !mutable {
            return Err(
                v.error("encountered mutable reference or box pointing to read-only memory")
            );
        }
        if !skip {
            v.track(target);
        }
        Ok(())
    }
}
