//! Layouts printed as rustc's `#[rustc_dump_layout(debug)]` prints them
//! (`{:#?}` of rustc's `LayoutData`, without its randomization seed), so
//! that tests can compare them with rustc's.

use super::abi::{
    BackendRepr, FieldsShape, Integer, Layout, Niche, Primitive, Scalar, TagEncoding,
    VariantLayout, Variants, WrappingRange,
};
use crate::ty::FloatTy;

/// A value as `{:#?}` prints it.
enum Debug {
    Atom(String),
    Struct(&'static str, Vec<(&'static str, Debug)>),
    Tuple(&'static str, Vec<Debug>),
    List(Vec<Debug>),
}

impl Debug {
    fn atom(text: impl ToString) -> Debug {
        Debug::Atom(text.to_string())
    }

    fn write(&self, out: &mut String, indent: usize) {
        let pad = |depth: usize| "    ".repeat(depth);
        match self {
            Debug::Atom(text) => out.push_str(text),
            Debug::Struct(name, fields) => {
                out.push_str(name);
                out.push_str(" {\n");
                for (field, value) in fields {
                    out.push_str(&pad(indent + 1));
                    out.push_str(field);
                    out.push_str(": ");
                    value.write(out, indent + 1);
                    out.push_str(",\n");
                }
                out.push_str(&pad(indent));
                out.push('}');
            }
            Debug::Tuple(name, items) if items.is_empty() => out.push_str(name),
            Debug::List(items) if items.is_empty() => out.push_str("[]"),
            Debug::Tuple(name, items) => {
                out.push_str(name);
                out.push_str("(\n");
                write_items(out, items, indent);
                out.push(')');
            }
            Debug::List(items) => {
                out.push_str("[\n");
                write_items(out, items, indent);
                out.push(']');
            }
        }
    }
}

fn write_items(out: &mut String, items: &[Debug], indent: usize) {
    for item in items {
        out.push_str(&"    ".repeat(indent + 1));
        item.write(out, indent + 1);
        out.push_str(",\n");
    }
    out.push_str(&"    ".repeat(indent));
}

/// `layout` as rustc prints it.
pub fn print_layout(layout: &Layout) -> String {
    let mut out = String::new();
    layout_debug(layout).write(&mut out, 0);
    out
}

fn layout_debug(layout: &Layout) -> Debug {
    Debug::Struct(
        "Layout",
        vec![
            ("size", size(layout.size)),
            (
                "align",
                Debug::Struct("AbiAlign", vec![("abi", align(layout.align))]),
            ),
            ("backend_repr", backend_repr(layout.backend_repr)),
            ("fields", fields(&layout.fields)),
            ("largest_niche", option_niche(layout.largest_niche)),
            ("uninhabited", Debug::atom(layout.uninhabited)),
            ("variants", variants(&layout.variants)),
            ("max_repr_align", Debug::atom("None")),
            ("unadjusted_abi_align", align(layout.unadjusted_abi_align)),
        ],
    )
}

fn size(bytes: u64) -> Debug {
    Debug::Atom(format!("Size({bytes} bytes)"))
}

fn align(bytes: u64) -> Debug {
    Debug::Atom(format!("Align({bytes} bytes)"))
}

fn backend_repr(repr: BackendRepr) -> Debug {
    match repr {
        BackendRepr::Scalar(a) => Debug::Tuple("Scalar", vec![scalar(a)]),
        BackendRepr::ScalarPair(a, b) => Debug::Tuple("ScalarPair", vec![scalar(a), scalar(b)]),
        BackendRepr::Memory { sized } => {
            Debug::Struct("Memory", vec![("sized", Debug::atom(sized))])
        }
    }
}

fn scalar(scalar: Scalar) -> Debug {
    match scalar {
        Scalar::Initialized { value, valid_range } => Debug::Struct(
            "Initialized",
            vec![
                ("value", primitive(value)),
                ("valid_range", range(valid_range)),
            ],
        ),
        Scalar::Union { value } => Debug::Struct("Union", vec![("value", primitive(value))]),
    }
}

fn primitive(primitive: Primitive) -> Debug {
    match primitive {
        Primitive::Int(int, signed) => {
            Debug::Tuple("Int", vec![Debug::atom(integer(int)), Debug::atom(signed)])
        }
        Primitive::Float(float) => Debug::Tuple(
            "Float",
            vec![Debug::atom(match float {
                FloatTy::F32 => "F32",
                FloatTy::F64 => "F64",
            })],
        ),
        Primitive::Pointer => Debug::Tuple(
            "Pointer",
            vec![Debug::Tuple("AddressSpace", vec![Debug::atom(0)])],
        ),
    }
}

fn integer(int: Integer) -> &'static str {
    match int {
        Integer::I8 => "I8",
        Integer::I16 => "I16",
        Integer::I32 => "I32",
        Integer::I64 => "I64",
        Integer::I128 => "I128",
    }
}

/// A range that wraps around prints as the two ranges it is.
fn range(range: WrappingRange) -> Debug {
    if range.start > range.end {
        Debug::Atom(format!("(..={}) | ({}..)", range.end, range.start))
    } else {
        Debug::Atom(format!("{}..={}", range.start, range.end))
    }
}

fn fields(shape: &FieldsShape) -> Debug {
    match shape {
        FieldsShape::Primitive => Debug::atom("Primitive"),
        FieldsShape::Union(count) => Debug::Tuple("Union", vec![Debug::atom(count)]),
        FieldsShape::Array { stride, count } => Debug::Struct(
            "Array",
            vec![("stride", size(*stride)), ("count", Debug::atom(count))],
        ),
        FieldsShape::Arbitrary {
            offsets,
            in_memory_order,
        } => Debug::Struct(
            "Arbitrary",
            vec![
                ("offsets", sizes(offsets)),
                ("in_memory_order", indices(in_memory_order)),
            ],
        ),
    }
}

fn sizes(offsets: &[u64]) -> Debug {
    Debug::List(offsets.iter().map(|&offset| size(offset)).collect())
}

fn indices(indices: &[u32]) -> Debug {
    Debug::List(indices.iter().map(Debug::atom).collect())
}

fn option_niche(niche: Option<Niche>) -> Debug {
    match niche {
        None => Debug::atom("None"),
        Some(niche) => Debug::Tuple(
            "Some",
            vec![Debug::Struct(
                "Niche",
                vec![
                    ("offset", size(niche.offset)),
                    ("value", primitive(niche.value)),
                    ("valid_range", range(niche.valid_range)),
                ],
            )],
        ),
    }
}

fn variants(variants: &Variants) -> Debug {
    match variants {
        Variants::Empty => Debug::atom("Empty"),
        Variants::Single { index } => Debug::Struct("Single", vec![("index", Debug::atom(index))]),
        Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            variants,
        } => Debug::Struct(
            "Multiple",
            vec![
                ("tag", scalar(*tag)),
                ("tag_encoding", encoding(*tag_encoding)),
                ("tag_field", Debug::atom(tag_field)),
                (
                    "variants",
                    Debug::List(variants.iter().map(variant).collect()),
                ),
            ],
        ),
    }
}

fn encoding(encoding: TagEncoding) -> Debug {
    match encoding {
        TagEncoding::Direct => Debug::atom("Direct"),
        TagEncoding::Niche {
            untagged_variant,
            niche_variants: (first, last),
            niche_start,
        } => Debug::Struct(
            "Niche",
            vec![
                ("untagged_variant", Debug::atom(untagged_variant)),
                ("niche_variants", Debug::Atom(format!("{first}..={last}"))),
                ("niche_start", Debug::atom(niche_start)),
            ],
        ),
    }
}

fn variant(variant: &VariantLayout) -> Debug {
    Debug::Struct(
        "VariantLayout",
        vec![
            ("size", size(variant.size)),
            ("backend_repr", backend_repr(variant.backend_repr)),
            ("field_offsets", sizes(&variant.field_offsets)),
            (
                "fields_in_memory_order",
                indices(&variant.fields_in_memory_order),
            ),
            ("largest_niche", option_niche(variant.largest_niche)),
            ("uninhabited", Debug::atom(variant.uninhabited)),
        ],
    )
}
