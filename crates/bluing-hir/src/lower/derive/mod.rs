//! The built-in derives. Each `#[derive(Trait)]` on a struct or enum
//! becomes the source of an impl, as rustc's derive macros write it, which
//! is parsed as a file of its own and collected into the item's module.
//! Problems in that source are reported at the derive (see
//! [`Expansion`]).
//!
//! The generated code names `std` by absolute paths, and its bindings are
//! hygienic: body lowering never resolves an identifier pattern in a
//! generated file to an item, so the user's items cannot capture them.

mod impls;

use bluing_base::{Code, TextRange};
use bluing_syntax::ra_ap_syntax::{
    AstNode, SyntaxKind, SyntaxNode,
    ast::{self, HasAttrs, HasGenericParams, HasModuleItem, HasName},
};

use super::{Collector, ModCtx, attrs};
use crate::Name;
use crate::files::Expansion;
use crate::hir::Loc;

/// What the derives see of a struct or enum.
pub(crate) struct Input {
    name: String,
    item: TextRange,
    derives: Vec<(Name, TextRange)>,
    generics: Option<ast::GenericParamList>,
    where_clause: Option<ast::WhereClause>,
    data: Data,
}

enum Data {
    Struct(Fields),
    Enum(Vec<Variant>),
}

struct Variant {
    name: String,
    fields: Fields,
    /// The text of an explicit discriminant.
    discriminant: Option<String>,
    /// The range of each `#[default]` on the variant.
    defaults: Vec<TextRange>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Unit,
    Tuple,
    Record,
}

struct Fields {
    shape: Shape,
    /// Each field's name (its index for tuple fields) and type.
    fields: Vec<(String, Option<ast::Type>)>,
}

impl Fields {
    fn of(list: Option<ast::FieldList>) -> Fields {
        match list {
            None => Fields {
                shape: Shape::Unit,
                fields: Vec::new(),
            },
            Some(ast::FieldList::TupleFieldList(list)) => Fields {
                shape: Shape::Tuple,
                fields: list
                    .fields()
                    .enumerate()
                    .map(|(index, field)| (index.to_string(), field.ty()))
                    .collect(),
            },
            Some(ast::FieldList::RecordFieldList(list)) => Fields {
                shape: Shape::Record,
                fields: list
                    .fields()
                    .filter_map(|field| Some((field.name()?.text().to_string(), field.ty())))
                    .collect(),
            },
        }
    }

    fn types(&self) -> impl Iterator<Item = &ast::Type> {
        self.fields.iter().filter_map(|(_, ty)| ty.as_ref())
    }
}

impl Input {
    pub fn of_struct(it: &ast::Struct) -> Input {
        Input::new(it, Data::Struct(Fields::of(it.field_list())))
    }

    pub fn of_enum(it: &ast::Enum) -> Input {
        let variants = it
            .variant_list()
            .into_iter()
            .flat_map(|list| list.variants())
            .filter_map(|variant| {
                Some(Variant {
                    name: variant.name()?.text().to_string(),
                    fields: Fields::of(variant.field_list()),
                    discriminant: variant
                        .const_arg()
                        .and_then(|arg| arg.expr())
                        .map(|expr| expr.syntax().text().to_string()),
                    defaults: attrs::defaults(&variant),
                })
            })
            .collect();
        Input::new(it, Data::Enum(variants))
    }

    fn new(it: &(impl HasAttrs + HasName + HasGenericParams), data: Data) -> Input {
        Input {
            name: it
                .name()
                .map_or_else(String::new, |name| name.text().to_string()),
            item: without_attrs(it.syntax()),
            derives: attrs::derives(it),
            generics: it.generic_param_list(),
            where_clause: it.where_clause(),
            data,
        }
    }

    fn derives(&self, name: &str) -> bool {
        self.derives
            .iter()
            .any(|(derive, _)| derive.as_str() == name)
    }

    fn type_params(&self) -> Vec<String> {
        self.generics
            .iter()
            .flat_map(|list| list.type_or_const_params())
            .filter_map(|param| match param {
                ast::TypeOrConstParam::Type(param) => Some(param.name()?.text().to_string()),
                ast::TypeOrConstParam::Const(_) => None,
            })
            .collect()
    }
}

/// The range of an item after its attributes, where problems of the item
/// itself are (not those of its derives).
fn without_attrs(node: &SyntaxNode) -> TextRange {
    let start = node
        .children_with_tokens()
        .find(|element| {
            !matches!(
                element.kind(),
                SyntaxKind::ATTR | SyntaxKind::WHITESPACE | SyntaxKind::COMMENT
            )
        })
        .map_or(node.text_range().start(), |element| {
            element.text_range().start()
        });
    TextRange::new(start, node.text_range().end())
}

impl Collector<'_> {
    /// Generates and collects the impls of the derives on an item.
    pub(super) fn expand_derives(&mut self, ctx: &ModCtx<'_>, input: &Input) {
        if input.name.is_empty() {
            return;
        }
        self.check_default_attrs(ctx, input);
        for (name, range) in &input.derives {
            let site = Loc {
                file: ctx.file,
                range: *range,
            };
            let Some(text) = self.derive_source(ctx, input, name, site) else {
                continue;
            };
            let origin = Expansion {
                derive: name.clone(),
                site,
                item: Loc {
                    file: ctx.file,
                    range: input.item,
                },
            };
            let path = self.files.get(ctx.file).path.clone();
            let path = crate::VfsPath::new(format!("{path}#derive({name})"));
            let file = self.load_with_origin(path, text, ctx.options, Some(origin));
            let features = internal_unstable(name.as_str());
            if !features.is_empty() {
                let features = features.iter().map(|&feature| Name::new(feature)).collect();
                self.hir.internal_unstable.insert(file, features);
            }
            let expansion = ModCtx {
                module: ctx.module,
                file,
                dir: ctx.dir.clone(),
                options: ctx.options,
                library: ctx.library,
            };
            let tree = self.files.get(file).tree.clone();
            self.collect_items(&expansion, tree.items());
        }
    }

    /// The source of one derive's impl, or `None` after reporting why there
    /// is none.
    fn derive_source(
        &mut self,
        ctx: &ModCtx<'_>,
        input: &Input,
        name: &Name,
        site: Loc,
    ) -> Option<String> {
        let std = if ctx.library { "crate" } else { "::std" };
        let generator = impls::Generator { input, std };
        match name.as_str() {
            "Clone" => Some(generator.clone()),
            "Copy" => Some(generator.copy()),
            "PartialEq" => Some(generator.partial_eq()),
            "Eq" => Some(generator.eq()),
            "PartialOrd" => Some(generator.partial_ord()),
            "Ord" => Some(generator.ord()),
            "Default" => {
                let variant = self.default_variant(input, site)?;
                Some(generator.default(variant))
            }
            "Debug" | "Hash" => {
                let module = if name.as_str() == "Debug" {
                    "fmt"
                } else {
                    "hash"
                };
                let message = format!(
                    "`derive({name})` needs `std::{module}`, which comes with the standard \
                     library of milestone 6 and is not supported yet"
                );
                self.error(site.file, site.range, Code::NotYetSupported, message);
                None
            }
            // Other names were rejected by the attribute check.
            _ => None,
        }
    }

    /// The variant `#[derive(Default)]` on an enum produces: the one marked
    /// `#[default]`, which must be a unit variant. `Some(None)` for a struct.
    fn default_variant<'i>(&mut self, input: &'i Input, site: Loc) -> Option<Option<&'i str>> {
        let Data::Enum(variants) = &input.data else {
            return Some(None);
        };
        let marked: Vec<&Variant> = variants
            .iter()
            .filter(|variant| !variant.defaults.is_empty())
            .collect();
        let mut ok = true;
        for variant in &marked {
            if variant.fields.shape != Shape::Unit || !variant.fields.fields.is_empty() {
                let message = "the `#[default]` attribute may only be used on unit enum variants";
                self.error(site.file, variant.defaults[0], Code::Attribute, message);
                ok = false;
            }
        }
        let count: usize = marked.iter().map(|variant| variant.defaults.len()).sum();
        if count == 0 {
            let message = "`#[derive(Default)]` on an enum needs a `#[default]` variant";
            self.error(site.file, site.range, Code::Attribute, message);
            return None;
        }
        if count > 1 {
            let message = "multiple declared defaults: mark only one variant `#[default]`";
            self.error(site.file, site.range, Code::Attribute, message);
            return None;
        }
        ok.then(|| Some(marked[0].name.as_str()))
    }

    /// `#[default]` belongs to `#[derive(Default)]`; without it, it names
    /// no attribute.
    fn check_default_attrs(&mut self, ctx: &ModCtx<'_>, input: &Input) {
        let Data::Enum(variants) = &input.data else {
            return;
        };
        if input.derives("Default") {
            return;
        }
        for range in variants.iter().flat_map(|variant| &variant.defaults) {
            let message = "`#[default]` may only be used in an enum that derives `Default`";
            self.error(ctx.file, *range, Code::Attribute, message);
        }
    }
}

/// The unstable features the code a derive writes uses (rustc's
/// `allow_internal_unstable` on the derive): `derive(PartialEq)` names
/// `StructuralPartialEq`.
fn internal_unstable(derive: &str) -> &'static [&'static str] {
    match derive {
        "PartialEq" => &["structural_match"],
        _ => &[],
    }
}
