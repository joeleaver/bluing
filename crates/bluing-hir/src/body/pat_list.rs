//! Lowering of patterns with lists of subpatterns: tuples, tuple structs,
//! structs, slices and or-patterns.

use bluing_base::Code;
use bluing_syntax::ra_ap_syntax::{
    AstNode,
    ast::{self, AstChildren, HasName, RangeItem},
};

use super::lower::Lowerer;
use super::{FieldPat, LocalId, Pat, PatId};
use crate::Name;

impl Lowerer<'_, '_> {
    pub(super) fn tuple_pat(&mut self, p: &ast::TuplePat, bound: &mut Vec<(Name, LocalId)>) -> Pat {
        let (elements, rest) = self.element_list(p.fields(), "tuple", bound);
        Pat::Tuple { elements, rest }
    }

    pub(super) fn tuple_struct_pat(
        &mut self,
        p: &ast::TupleStructPat,
        bound: &mut Vec<(Name, LocalId)>,
    ) -> Pat {
        let path = p
            .path()
            .and_then(|path| self.with_types(|types| types.path(&path)));
        let (elements, rest) = self.element_list(p.fields(), "tuple struct", bound);
        match path {
            Some(path) => Pat::TupleStruct {
                path,
                elements,
                rest,
            },
            None => Pat::Missing,
        }
    }

    /// The elements of a tuple or tuple struct pattern, and where `..` is
    /// among them.
    fn element_list(
        &mut self,
        fields: AstChildren<ast::Pat>,
        what: &str,
        bound: &mut Vec<(Name, LocalId)>,
    ) -> (Vec<PatId>, Option<usize>) {
        let mut elements = Vec::new();
        let mut rest = None;
        for field in fields {
            let range = field.syntax().text_range();
            let is_rest = match &field {
                ast::Pat::RestPat(_) => true,
                ast::Pat::IdentPat(ident) if matches!(ident.pat(), Some(ast::Pat::RestPat(_))) => {
                    let name = ident.name().map(|name| name.text().to_string());
                    let message = format!(
                        "`{} @` is not allowed in a {what}",
                        name.unwrap_or_default()
                    );
                    self.error(range, Code::Pattern, message);
                    true
                }
                _ => false,
            };
            if !is_rest {
                elements.push(self.pat(Some(&field), bound));
            } else if rest.is_some() {
                let message = format!("`..` can only be used once per {what} pattern");
                self.error(range, Code::Pattern, message);
            } else {
                rest = Some(elements.len());
            }
        }
        (elements, rest)
    }

    pub(super) fn record_pat(
        &mut self,
        p: &ast::RecordPat,
        bound: &mut Vec<(Name, LocalId)>,
    ) -> Pat {
        let path = p
            .path()
            .and_then(|path| self.with_types(|types| types.path(&path)));
        let list = p.record_pat_field_list();
        let mut fields = Vec::new();
        for field in list.iter().flat_map(|list| list.fields()) {
            let field_range = field.syntax().text_range();
            let name = match (field.name_ref(), field.pat()) {
                (Some(name), _) => Name::new(name.text()),
                // Shorthand `S { x }`: the field name is the binding's name.
                (None, Some(ast::Pat::IdentPat(ident))) => match ident.name() {
                    Some(name) => Name::new(name.text()),
                    None => continue,
                },
                _ => continue,
            };
            let pat = self.pat(field.pat().as_ref(), bound);
            fields.push(FieldPat {
                name,
                range: field_range,
                pat,
            });
        }
        let has_rest = list.is_some_and(|list| list.rest_pat().is_some());
        match path {
            Some(path) => Pat::Struct {
                path,
                fields,
                has_rest,
            },
            None => Pat::Missing,
        }
    }

    pub(super) fn slice_pat(&mut self, p: &ast::SlicePat, bound: &mut Vec<(Name, LocalId)>) -> Pat {
        let mut prefix = Vec::new();
        let mut rest = None;
        let mut suffix = Vec::new();
        for element in p.pats() {
            let range = element.syntax().text_range();
            let rest_pat = match &element {
                ast::Pat::RestPat(_) => Some(Pat::Wild),
                ast::Pat::IdentPat(ident) if matches!(ident.pat(), Some(ast::Pat::RestPat(_))) => {
                    Some(self.ident_pat(ident, bound, true))
                }
                ast::Pat::RangePat(range_pat)
                    if range_pat.start().is_some() && range_pat.end().is_none() =>
                {
                    let message = "`start..` patterns in slices are unstable and not supported in Bluing; add parentheses: `(start..)`";
                    self.error(range, Code::Unsupported, message);
                    None
                }
                _ => None,
            };
            match rest_pat {
                Some(_) if rest.is_some() => {
                    let message = "`..` can only be used once per slice pattern";
                    self.error(range, Code::Pattern, message);
                }
                Some(pat) => rest = Some(self.alloc_pat(pat, range)),
                None => {
                    let id = self.pat(Some(&element), bound);
                    match rest {
                        Some(_) => suffix.push(id),
                        None => prefix.push(id),
                    }
                }
            }
        }
        Pat::Slice {
            prefix,
            rest,
            suffix,
        }
    }

    /// Lowers `a | b`. The first alternative introduces the bindings; the
    /// others must bind the same names, which refer to the same locals.
    pub(super) fn or_pat(&mut self, p: &ast::OrPat, bound: &mut Vec<(Name, LocalId)>) -> Pat {
        let start = bound.len();
        let reuse_len = self.or_reuse.len();
        let mut alternatives = Vec::new();
        let mut first: Vec<(Name, LocalId)> = Vec::new();
        let mut first_range = None;
        for (index, alternative) in p.pats().enumerate() {
            let range = alternative.syntax().text_range();
            let mut alt_bound = bound[..start].to_vec();
            let id = self.pat(Some(&alternative), &mut alt_bound);
            alternatives.push(id);
            let names = alt_bound.split_off(start);
            if index == 0 {
                for &(ref name, local) in &names {
                    let annotation = self.annotations[local];
                    self.or_reuse.push((name.clone(), local, annotation));
                }
                first = names;
                first_range = Some(range);
                continue;
            }
            for (name, _) in &first {
                if !names.iter().any(|(n, _)| n == name) {
                    let message = format!("variable `{name}` is not bound in all patterns");
                    self.error(range, Code::Pattern, message);
                }
            }
            for (name, _) in &names {
                if !first.iter().any(|(n, _)| n == name) {
                    let message = format!("variable `{name}` is not bound in all patterns");
                    let range = first_range.expect("the first alternative was lowered");
                    self.error(range, Code::Pattern, message);
                }
            }
        }
        self.or_reuse.truncate(reuse_len);
        bound.truncate(start);
        bound.extend(first);
        Pat::Or(alternatives)
    }
}
