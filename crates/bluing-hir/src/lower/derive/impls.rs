//! The source of each derive's impl, following rustc's expansions: the
//! same bounds (every type parameter, and every field type that is a path
//! through a type parameter, such as `T::Item`) and the same bodies.

use bluing_syntax::ra_ap_syntax::{
    AstNode,
    ast::{self, HasName, HasTypeBounds},
};

use super::{Data, Fields, Input, Shape, Variant};

pub(super) struct Generator<'a> {
    pub input: &'a Input,
    /// The path of the standard library: `::std`, or `crate` inside it.
    pub std: &'static str,
}

impl Generator<'_> {
    pub fn clone(&self) -> String {
        let std = self.std;
        let clone = format!("{std}::clone::Clone");
        // With `Copy` derived too and no type parameters, `clone` copies,
        // after checking that every field is `Clone`.
        let body = if self.input.derives("Copy") && self.input.type_params().is_empty() {
            let mut body = String::new();
            for ty in self.all_field_types() {
                body.push_str(&format!("let _ = <{ty} as {clone}>::clone;\n"));
            }
            body + "*self"
        } else {
            match &self.input.data {
                Data::Struct(fields) => construct("Self", fields, |name, _| {
                    format!("{clone}::clone(&self.{name})")
                }),
                Data::Enum(variants) => self.match_self(variants, |variant| {
                    let path = format!("Self::{}", variant.name);
                    construct(&path, &variant.fields, |_, index| {
                        format!("{clone}::clone(__self_{index})")
                    })
                }),
            }
        };
        self.impl_(
            &clone,
            Some(&clone),
            &format!("fn clone(&self) -> Self {{\n{body}\n}}"),
        )
    }

    pub fn copy(&self) -> String {
        let copy = format!("{}::marker::Copy", self.std);
        self.impl_(&copy, Some(&copy), "")
    }

    /// `StructuralPartialEq`, which marks the type's equality as its
    /// fields' (for constants in patterns), then `PartialEq`, as rustc's
    /// derive writes them.
    pub fn partial_eq(&self) -> String {
        let structural = format!("{}::marker::StructuralPartialEq", self.std);
        let structural = self.impl_(&structural, None, "");
        let trait_path = format!("{}::cmp::PartialEq", self.std);
        let body = match &self.input.data {
            Data::Struct(fields) => {
                let compared: Vec<String> = fields
                    .fields
                    .iter()
                    .map(|(name, _)| format!("self.{name} == other.{name}"))
                    .collect();
                conjunction(&compared)
            }
            Data::Enum(variants) => self.match_pair(variants, true, "false", |variant| {
                let compared: Vec<String> = (0..variant.fields.fields.len())
                    .map(|index| format!("*__self_{index} == *__arg1_{index}"))
                    .collect();
                conjunction(&compared)
            }),
        };
        let method = format!("fn eq(&self, other: &Self) -> bool {{\n{body}\n}}");
        structural + &self.impl_(&trait_path, Some(&trait_path), &method)
    }

    pub fn eq(&self) -> String {
        let trait_path = format!("{}::cmp::Eq", self.std);
        let mut body = String::new();
        for ty in self.all_field_types() {
            body.push_str(&format!(
                "let _ = <{ty} as {trait_path}>::assert_receiver_is_total_eq;\n"
            ));
        }
        let method = format!("fn assert_receiver_is_total_eq(&self) {{\n{body}}}");
        self.impl_(&trait_path, Some(&trait_path), &method)
    }

    pub fn partial_ord(&self) -> String {
        let std = self.std;
        let trait_path = format!("{std}::cmp::PartialOrd");
        let ordering = format!("{std}::option::Option<{std}::cmp::Ordering>");
        let equal = format!("{std}::option::Option::Some({std}::cmp::Ordering::Equal)");
        let call = format!("{trait_path}::partial_cmp");
        let body = self.ordering(&call, &equal);
        let method = format!("fn partial_cmp(&self, other: &Self) -> {ordering} {{\n{body}\n}}");
        self.impl_(&trait_path, Some(&trait_path), &method)
    }

    pub fn ord(&self) -> String {
        let std = self.std;
        let trait_path = format!("{std}::cmp::Ord");
        let ordering = format!("{std}::cmp::Ordering");
        let call = format!("{trait_path}::cmp");
        let body = self.ordering(&call, &format!("{ordering}::Equal"));
        let method = format!("fn cmp(&self, other: &Self) -> {ordering} {{\n{body}\n}}");
        self.impl_(&trait_path, Some(&trait_path), &method)
    }

    /// `Default` for a struct, or for an enum with its `#[default]` unit
    /// variant. An enum's impl has no bounds, as in rustc.
    pub fn default(&self, variant: Option<&str>) -> String {
        let trait_path = format!("{}::default::Default", self.std);
        let body = match (&self.input.data, variant) {
            (Data::Struct(fields), _) => {
                construct("Self", fields, |_, _| format!("{trait_path}::default()"))
            }
            (Data::Enum(_), variant) => format!("Self::{}", variant.unwrap_or_default()),
        };
        let bound = matches!(self.input.data, Data::Struct(_)).then_some(trait_path.as_str());
        let method = format!("fn default() -> Self {{\n{body}\n}}");
        self.impl_(&trait_path, bound, &method)
    }

    /// The body of `partial_cmp` or `cmp`: fields compared in order, the
    /// first that differs deciding; variants by their discriminants.
    fn ordering(&self, call: &str, equal: &str) -> String {
        match &self.input.data {
            Data::Struct(fields) => {
                let pairs: Vec<(String, String)> = fields
                    .fields
                    .iter()
                    .map(|(name, _)| (format!("&self.{name}"), format!("&other.{name}")))
                    .collect();
                chain(&pairs, call, equal)
            }
            Data::Enum(variants) if variants.iter().all(|v| v.fields.fields.is_empty()) => {
                self.compare_discriminants(variants, call)
            }
            Data::Enum(variants) => {
                let otherwise = self.compare_discriminants(variants, call);
                self.match_pair(variants, false, &otherwise, |variant| {
                    let pairs: Vec<(String, String)> = (0..variant.fields.fields.len())
                        .map(|index| (format!("__self_{index}"), format!("__arg1_{index}")))
                        .collect();
                    chain(&pairs, call, equal)
                })
            }
        }
    }

    /// Compares the discriminants of `self` and `other`, as `isize` (every
    /// Bluing enum's discriminant type).
    fn compare_discriminants(&self, variants: &[Variant], call: &str) -> String {
        if variants.is_empty() {
            return "match *self {}".to_owned();
        }
        let mut arms = String::new();
        let mut explicit: Option<&str> = None;
        let mut offset = 0;
        for variant in variants {
            if let Some(discriminant) = &variant.discriminant {
                explicit = Some(discriminant);
                offset = 0;
            }
            let value = match explicit {
                Some(expr) if offset == 0 => format!("({expr})"),
                Some(expr) => format!("({expr}) + {offset}"),
                None => offset.to_string(),
            };
            offset += 1;
            let pattern = wildcard(&format!("Self::{}", variant.name), &variant.fields);
            arms.push_str(&format!("{pattern} => {value},\n"));
        }
        format!(
            "let __self_discr: isize = match self {{\n{arms}}};\n\
             let __arg1_discr: isize = match other {{\n{arms}}};\n\
             {call}(&__self_discr, &__arg1_discr)"
        )
    }

    /// `match self`, one arm per variant binding its fields to `__self_i`.
    fn match_self(&self, variants: &[Variant], arm: impl Fn(&Variant) -> String) -> String {
        if variants.is_empty() {
            return "match *self {}".to_owned();
        }
        let mut arms = String::new();
        for variant in variants {
            let path = format!("Self::{}", variant.name);
            let pattern = bind(&path, &variant.fields, "__self");
            arms.push_str(&format!("{pattern} => {},\n", arm(variant)));
        }
        format!("match self {{\n{arms}}}")
    }

    /// `match (self, other)`, one arm per variant (with `every_variant`,
    /// else only those with fields) binding the fields to `__self_i` and
    /// `__arg1_i`, and `otherwise` for the rest when there is more than one
    /// variant.
    fn match_pair(
        &self,
        variants: &[Variant],
        every_variant: bool,
        otherwise: &str,
        arm: impl Fn(&Variant) -> String,
    ) -> String {
        if variants.is_empty() {
            return "match *self {}".to_owned();
        }
        let mut arms = String::new();
        for variant in variants {
            if !every_variant && variant.fields.fields.is_empty() {
                continue;
            }
            let path = format!("Self::{}", variant.name);
            let left = bind(&path, &variant.fields, "__self");
            let right = bind(&path, &variant.fields, "__arg1");
            arms.push_str(&format!("({left}, {right}) => {},\n", arm(variant)));
        }
        if variants.len() > 1 {
            arms.push_str(&format!("_ => {{\n{otherwise}\n}}\n"));
        }
        format!("match (self, other) {{\n{arms}}}")
    }

    /// Every field type of every variant, as written.
    fn all_field_types(&self) -> Vec<String> {
        self.field_types()
            .map(|ty| ty.syntax().text().to_string())
            .collect()
    }

    fn field_types(&self) -> Box<dyn Iterator<Item = &ast::Type> + '_> {
        match &self.input.data {
            Data::Struct(fields) => Box::new(fields.types()),
            Data::Enum(variants) => Box::new(variants.iter().flat_map(|v| v.fields.types())),
        }
    }

    /// `impl<...> Trait for Name<...> where ... { items }`, every type
    /// parameter and field type through one bounded by `bound`.
    fn impl_(&self, trait_path: &str, bound: Option<&str>, items: &str) -> String {
        let input = self.input;
        let mut params = Vec::new();
        let mut args = Vec::new();
        for param in input.generics.iter().flat_map(|list| list.generic_params()) {
            match param {
                ast::GenericParam::LifetimeParam(param) => {
                    let Some(lifetime) = param.lifetime() else {
                        continue;
                    };
                    args.push(lifetime.to_string());
                    params.push(with_bounds(
                        lifetime.to_string(),
                        param.type_bound_list(),
                        None,
                    ));
                }
                ast::GenericParam::TypeParam(param) => {
                    let Some(name) = param.name() else { continue };
                    args.push(name.to_string());
                    params.push(with_bounds(
                        name.to_string(),
                        param.type_bound_list(),
                        bound,
                    ));
                }
                ast::GenericParam::ConstParam(param) => {
                    let (Some(name), Some(ty)) = (param.name(), param.ty()) else {
                        continue;
                    };
                    args.push(name.to_string());
                    params.push(format!("const {name}: {ty}"));
                }
            }
        }
        let mut predicates: Vec<String> = input
            .where_clause
            .iter()
            .flat_map(|clause| clause.predicates())
            .map(|predicate| predicate.to_string())
            .collect();
        if let Some(bound) = bound {
            for ty in self.param_paths() {
                predicates.push(format!("{ty}: {bound}"));
            }
        }
        let params = if params.is_empty() {
            String::new()
        } else {
            format!("<{}>", params.join(", "))
        };
        let args = if args.is_empty() {
            String::new()
        } else {
            format!("<{}>", args.join(", "))
        };
        let where_clause = if predicates.is_empty() {
            String::new()
        } else {
            format!(" where {}", predicates.join(", "))
        };
        format!(
            "impl{params} {trait_path} for {}{args}{where_clause} {{\n{items}\n}}\n",
            input.name
        )
    }

    /// The paths through a type parameter (`T::Item`) in the field types,
    /// which rustc's derives bound like the parameters.
    fn param_paths(&self) -> Vec<String> {
        let params = self.input.type_params();
        let mut found: Vec<String> = Vec::new();
        for ty in self.field_types() {
            for path_ty in ty.syntax().descendants().filter_map(ast::PathType::cast) {
                let Some(path) = path_ty.path() else { continue };
                let through_param = path.qualifier().is_some()
                    && path
                        .first_segment()
                        .and_then(|segment| segment.name_ref())
                        .is_some_and(|name| params.iter().any(|param| *param == name.text()));
                let text = path_ty.syntax().text().to_string();
                if through_param && !found.contains(&text) {
                    found.push(text);
                }
            }
        }
        found
    }
}

/// A generic parameter with its bounds, plus `extra`.
fn with_bounds(name: String, bounds: Option<ast::TypeBoundList>, extra: Option<&str>) -> String {
    let bounds = bounds
        .map(|list| list.to_string())
        .filter(|text| !text.is_empty());
    match (bounds, extra) {
        (None, None) => name,
        (Some(bounds), None) => format!("{name}: {bounds}"),
        (None, Some(extra)) => format!("{name}: {extra}"),
        (Some(bounds), Some(extra)) => format!("{name}: {bounds} + {extra}"),
    }
}

/// `path`, `path(a, b)` or `path { x: a, y: b }`, with each field's value
/// from its name and index.
fn construct(path: &str, fields: &Fields, value: impl Fn(&str, usize) -> String) -> String {
    let values = fields
        .fields
        .iter()
        .enumerate()
        .map(|(index, (name, _))| (name.as_str(), value(name, index)));
    match fields.shape {
        Shape::Unit => path.to_owned(),
        Shape::Tuple => {
            let values: Vec<String> = values.map(|(_, value)| value).collect();
            format!("{path}({})", values.join(", "))
        }
        Shape::Record => {
            let values: Vec<String> = values
                .map(|(name, value)| format!("{name}: {value}"))
                .collect();
            format!("{path} {{ {} }}", values.join(", "))
        }
    }
}

/// A pattern binding each field to `{prefix}_{index}`.
fn bind(path: &str, fields: &Fields, prefix: &str) -> String {
    construct(path, fields, |_, index| format!("{prefix}_{index}"))
}

/// A pattern matching the variant whatever its fields.
fn wildcard(path: &str, fields: &Fields) -> String {
    match fields.shape {
        Shape::Unit => path.to_owned(),
        Shape::Tuple => format!("{path}(..)"),
        Shape::Record => format!("{path} {{ .. }}"),
    }
}

/// `a && b && ...`, or `true` for none.
fn conjunction(terms: &[String]) -> String {
    if terms.is_empty() {
        "true".to_owned()
    } else {
        terms.join(" && ")
    }
}

/// Compares the pairs in order with `call`, the first one that is not
/// `equal` deciding.
fn chain(pairs: &[(String, String)], call: &str, equal: &str) -> String {
    match pairs {
        [] => equal.to_owned(),
        [(a, b)] => format!("{call}({a}, {b})"),
        [(a, b), rest @ ..] => format!(
            "match {call}({a}, {b}) {{\n{equal} => {},\ncmp => cmp,\n}}",
            chain(rest, call, equal)
        ),
    }
}
