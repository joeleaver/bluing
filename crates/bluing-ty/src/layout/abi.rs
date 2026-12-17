//! The representation of types in memory, as rustc's `rustc_abi` describes
//! it, for `wasm32-unknown-unknown` (data layout
//! `e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20`):
//! pointers are 4 bytes, every integer and float is aligned to its size,
//! and aggregates need no alignment of their own.

use crate::ty::FloatTy;

/// The size of objects is less than this many bytes (`isize::MAX + 1`).
pub const OBJ_SIZE_BOUND: u64 = 1 << 31;

/// The smallest integer a `repr(C)` enum's tag is.
pub const C_ENUM_MIN_SIZE: Integer = Integer::I32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Integer {
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl Integer {
    pub fn size(self) -> u64 {
        match self {
            Integer::I8 => 1,
            Integer::I16 => 2,
            Integer::I32 => 4,
            Integer::I64 => 8,
            Integer::I128 => 16,
        }
    }

    /// Every integer is aligned to its size on wasm32.
    pub fn align(self) -> u64 {
        self.size()
    }

    /// The pointer-sized integer.
    pub fn ptr_sized() -> Integer {
        Integer::I32
    }

    pub fn signed_max(self) -> i128 {
        match self {
            Integer::I128 => i128::MAX,
            other => (1i128 << (other.size() * 8 - 1)) - 1,
        }
    }

    /// The smallest integer for the signed value.
    pub fn fit_signed(x: i128) -> Integer {
        match x {
            -0x80..=0x7f => Integer::I8,
            -0x8000..=0x7fff => Integer::I16,
            -0x8000_0000..=0x7fff_ffff => Integer::I32,
            -0x8000_0000_0000_0000..=0x7fff_ffff_ffff_ffff => Integer::I64,
            _ => Integer::I128,
        }
    }

    /// The smallest integer for the unsigned value.
    pub fn fit_unsigned(x: u128) -> Integer {
        match x {
            0..=0xff => Integer::I8,
            0x100..=0xffff => Integer::I16,
            0x1_0000..=0xffff_ffff => Integer::I32,
            0x1_0000_0000..=0xffff_ffff_ffff_ffff => Integer::I64,
            _ => Integer::I128,
        }
    }

    /// The smallest integer whose size and alignment are `align`.
    pub fn for_align(align: u64) -> Option<Integer> {
        [
            Integer::I8,
            Integer::I16,
            Integer::I32,
            Integer::I64,
            Integer::I128,
        ]
        .into_iter()
        .find(|candidate| candidate.align() == align && candidate.size() == align)
    }
}

/// A value a scalar holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    /// An integer, and whether it is signed.
    Int(Integer, bool),
    Float(FloatTy),
    Pointer,
}

impl Primitive {
    pub fn size(self) -> u64 {
        match self {
            Primitive::Int(int, _) => int.size(),
            Primitive::Float(FloatTy::F32) => 4,
            Primitive::Float(FloatTy::F64) => 8,
            Primitive::Pointer => 4,
        }
    }

    pub fn align(self) -> u64 {
        self.size()
    }
}

/// The values a scalar may have: `start..=end`, wrapping around the
/// largest value when `start > end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WrappingRange {
    pub start: u128,
    pub end: u128,
}

impl WrappingRange {
    /// Every value of `size` bytes.
    pub fn full(size: u64) -> WrappingRange {
        WrappingRange {
            start: 0,
            end: unsigned_int_max(size),
        }
    }

    pub fn with_start(self, start: u128) -> WrappingRange {
        WrappingRange { start, ..self }
    }

    pub fn with_end(self, end: u128) -> WrappingRange {
        WrappingRange { end, ..self }
    }

    /// Whether every value of `size` bytes is valid.
    pub fn is_full_for(self, size: u64) -> bool {
        let max = unsigned_int_max(size);
        self.start == self.end.wrapping_add(1) & max
    }
}

/// A scalar: its value, and the values it may have (all, if `Union`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    Initialized {
        value: Primitive,
        valid_range: WrappingRange,
    },
    /// A scalar that may be uninitialized, in a union-like place.
    Union { value: Primitive },
}

impl Scalar {
    /// `value` with every value valid.
    pub fn full(value: Primitive) -> Scalar {
        Scalar::Initialized {
            value,
            valid_range: WrappingRange::full(value.size()),
        }
    }

    pub fn primitive(self) -> Primitive {
        match self {
            Scalar::Initialized { value, .. } | Scalar::Union { value } => value,
        }
    }

    pub fn size(self) -> u64 {
        self.primitive().size()
    }

    pub fn align(self) -> u64 {
        self.primitive().align()
    }

    pub fn valid_range(self) -> WrappingRange {
        match self {
            Scalar::Initialized { valid_range, .. } => valid_range,
            Scalar::Union { value } => WrappingRange::full(value.size()),
        }
    }

    /// The same scalar, which may now be uninitialized.
    pub fn to_union(self) -> Scalar {
        Scalar::Union {
            value: self.primitive(),
        }
    }
}

/// Values a scalar inside a layout cannot have, which enums use to store
/// which variant they are.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Niche {
    pub offset: u64,
    pub value: Primitive,
    pub valid_range: WrappingRange,
}

impl Niche {
    pub fn from_scalar(offset: u64, scalar: Scalar) -> Option<Niche> {
        let Scalar::Initialized { value, valid_range } = scalar else {
            return None;
        };
        let niche = Niche {
            offset,
            value,
            valid_range,
        };
        (niche.available() > 0).then_some(niche)
    }

    /// How many values are invalid.
    pub fn available(self) -> u128 {
        let max = unsigned_int_max(self.value.size());
        let start = self.valid_range.end.wrapping_add(1);
        let end = self.valid_range.start;
        end.wrapping_sub(start) & max
    }

    /// Reserves `count` invalid values: the first, and the scalar with the
    /// valid range grown to include them; `None` if there are not enough.
    pub fn reserve(self, count: u128) -> Option<(u128, Scalar)> {
        assert!(count > 0);
        let Niche {
            value,
            valid_range: v,
            ..
        } = self;
        let size = value.size();
        let max = unsigned_int_max(size);
        let available = v.start.wrapping_sub(v.end).wrapping_sub(1) & max;
        if count > available {
            return None;
        }
        // As rustc: the bound closest to zero, without moving past it if
        // that can be helped, so that `None` of an `Option` is zero.
        let move_start = |v: WrappingRange| {
            let start = v.start.wrapping_sub(count) & max;
            let valid_range = v.with_start(start);
            Some((start, Scalar::Initialized { value, valid_range }))
        };
        let move_end = |v: WrappingRange| {
            let start = v.end.wrapping_add(1) & max;
            let end = v.end.wrapping_add(count) & max;
            let valid_range = v.with_end(end);
            Some((start, Scalar::Initialized { value, valid_range }))
        };
        let distance_end_zero = max - v.end;
        let is_bool = size == 1 && v == WrappingRange { start: 0, end: 1 };
        if count == 1 && !is_bool {
            let next_up = sign_extend(v.end.wrapping_add(1), size).unsigned_abs();
            let next_down = sign_extend(v.start.wrapping_sub(1), size).unsigned_abs();
            if next_down <= next_up {
                move_start(v)
            } else {
                move_end(v)
            }
        } else if v.start > v.end {
            move_end(v)
        } else if v.start <= distance_end_zero {
            if count <= v.start {
                move_start(v)
            } else {
                move_end(v)
            }
        } else {
            let end = v.end.wrapping_add(count) & max;
            let overshot_zero = (1..=v.end).contains(&end);
            if overshot_zero {
                move_start(v)
            } else {
                move_end(v)
            }
        }
    }
}

/// How a layout is passed around by value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BackendRepr {
    Scalar(Scalar),
    ScalarPair(Scalar, Scalar),
    /// In memory; `sized` is false for slices, `str` and structs ending in
    /// them.
    Memory {
        sized: bool,
    },
}

/// Where a layout's fields are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FieldsShape {
    /// A scalar, or a type without values.
    Primitive,
    /// All fields at offset 0.
    Union(usize),
    /// `count` elements, `stride` bytes apart.
    Array { stride: u64, count: u64 },
    /// Each field's offset, and the fields by increasing offset.
    Arbitrary {
        offsets: Vec<u64>,
        in_memory_order: Vec<u32>,
    },
}

impl FieldsShape {
    pub fn count(&self) -> usize {
        match self {
            FieldsShape::Primitive => 0,
            FieldsShape::Union(count) => *count,
            FieldsShape::Array { count, .. } => *count as usize,
            FieldsShape::Arbitrary { offsets, .. } => offsets.len(),
        }
    }

    pub fn offset(&self, index: usize) -> u64 {
        match self {
            FieldsShape::Primitive => unreachable!("a primitive has no fields"),
            FieldsShape::Union(_) => 0,
            FieldsShape::Array { stride, .. } => stride * index as u64,
            FieldsShape::Arbitrary { offsets, .. } => offsets[index],
        }
    }

    /// The field indices by increasing offset.
    pub fn by_increasing_offset(&self) -> Vec<usize> {
        match self {
            FieldsShape::Arbitrary {
                in_memory_order, ..
            } => in_memory_order
                .iter()
                .map(|&index| index as usize)
                .collect(),
            other => (0..other.count()).collect(),
        }
    }
}

/// How the tag of an enum with several variants encodes the variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TagEncoding {
    /// The tag is the discriminant.
    Direct,
    /// The variants `niche_variants` are the tag's values from
    /// `niche_start` on, in a niche of `untagged_variant`'s fields; any
    /// other value is `untagged_variant`.
    Niche {
        untagged_variant: u32,
        niche_variants: (u32, u32),
        niche_start: u128,
    },
}

/// The variants of a layout.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Variants {
    /// An enum without values: no variant.
    Empty,
    /// A struct, or an enum laid out as its one variant `index`.
    Single { index: u32 },
    /// An enum with a tag (field `tag_field` of the layout's fields).
    Multiple {
        tag: Scalar,
        tag_encoding: TagEncoding,
        tag_field: u32,
        variants: Vec<VariantLayout>,
    },
}

/// The layout of one variant of an enum with several.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VariantLayout {
    pub size: u64,
    pub backend_repr: BackendRepr,
    pub field_offsets: Vec<u64>,
    pub fields_in_memory_order: Vec<u32>,
    pub largest_niche: Option<Niche>,
    pub uninhabited: bool,
}

impl VariantLayout {
    pub fn from_layout(layout: Layout) -> VariantLayout {
        let FieldsShape::Arbitrary {
            offsets,
            in_memory_order,
        } = layout.fields
        else {
            unreachable!("a variant's fields are arbitrary")
        };
        VariantLayout {
            size: layout.size,
            backend_repr: layout.backend_repr,
            field_offsets: offsets,
            fields_in_memory_order: in_memory_order,
            largest_niche: layout.largest_niche,
            uninhabited: layout.uninhabited,
        }
    }

    pub fn has_fields(&self) -> bool {
        !self.field_offsets.is_empty()
    }
}

/// The layout of a type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Layout {
    pub size: u64,
    /// The alignment in bytes.
    pub align: u64,
    pub backend_repr: BackendRepr,
    pub fields: FieldsShape,
    pub largest_niche: Option<Niche>,
    pub uninhabited: bool,
    pub variants: Variants,
    /// The alignment without `repr(align)`, which Bluing does not support.
    pub unadjusted_abi_align: u64,
}

impl Layout {
    /// The layout of variant `index` of a value of this layout, with
    /// `field_count` fields (rustc's `for_variant`): the variant's own,
    /// or for a variant a single-variant layout does not have, one
    /// without size or values.
    pub fn for_variant(&self, index: u32, field_count: usize) -> Layout {
        match &self.variants {
            Variants::Multiple { variants, .. } => {
                let variant = &variants[index as usize];
                Layout {
                    size: variant.size,
                    align: self.align,
                    backend_repr: variant.backend_repr,
                    fields: FieldsShape::Arbitrary {
                        offsets: variant.field_offsets.clone(),
                        in_memory_order: variant.fields_in_memory_order.clone(),
                    },
                    largest_niche: variant.largest_niche,
                    uninhabited: variant.uninhabited,
                    variants: Variants::Single { index },
                    unadjusted_abi_align: self.unadjusted_abi_align,
                }
            }
            Variants::Single { index: only } if *only == index => self.clone(),
            Variants::Single { .. } | Variants::Empty => Layout {
                size: 0,
                align: 1,
                backend_repr: BackendRepr::Memory { sized: true },
                fields: FieldsShape::Arbitrary {
                    offsets: vec![0; field_count],
                    in_memory_order: (0..field_count as u32).collect(),
                },
                largest_niche: None,
                uninhabited: true,
                variants: Variants::Single { index },
                unadjusted_abi_align: 1,
            },
        }
    }

    pub fn is_unsized(&self) -> bool {
        matches!(self.backend_repr, BackendRepr::Memory { sized: false })
    }

    /// Sized with size 0.
    pub fn is_zst(&self) -> bool {
        match self.backend_repr {
            BackendRepr::Scalar(_) | BackendRepr::ScalarPair(..) => false,
            BackendRepr::Memory { sized } => sized && self.size == 0,
        }
    }

    /// A zero-sized type of alignment 1.
    pub fn is_1zst(&self) -> bool {
        !self.is_unsized() && self.size == 0 && self.align == 1
    }
}

/// The largest unsigned value of `size` bytes.
pub fn unsigned_int_max(size: u64) -> u128 {
    if size >= 16 {
        u128::MAX
    } else {
        (1u128 << (size * 8)) - 1
    }
}

/// `value`, a `size`-byte integer, sign-extended.
pub fn sign_extend(value: u128, size: u64) -> i128 {
    if size >= 16 {
        return value as i128;
    }
    let shift = 128 - size * 8;
    ((value << shift) as i128) >> shift
}

/// `offset` rounded up to a multiple of `align`.
pub fn align_to(offset: u64, align: u64) -> u64 {
    offset.div_ceil(align) * align
}
