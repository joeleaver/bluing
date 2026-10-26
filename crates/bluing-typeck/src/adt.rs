//! Structs and their fields: field access, struct literals, and the struct
//! a struct literal or pattern names.

use bluing_base::{Code, TextRange};
use bluing_hir::body::{ExprId, FieldInit};
use bluing_hir::hir::{Fields, Path};
use bluing_hir::resolve::{FieldOwner, Res, SelfTyOf};
use bluing_hir::{DefId, GenericOwner, Name, StructId, VariantId};
use bluing_ty::fold::subst;
use bluing_ty::ty::{AdtId, InferTy, Substs, Ty, TyKind};

use crate::assoc::TypeRelative;
use crate::fn_ctxt::FnCtxt;

/// The struct or variant a struct literal or pattern names, with its type.
pub struct Named {
    pub ty: Ty,
    pub owner: FieldOwner,
    pub substs: Substs,
    pub is_variant: bool,
    /// For messages: `S` or `E::V`.
    pub name: String,
}

impl FnCtxt<'_, '_> {
    pub fn check_field(
        &mut self,
        expr: ExprId,
        base: ExprId,
        name: &Name,
        name_range: TextRange,
    ) -> Ty {
        let base_ty = self.check_expr(base);
        let base_ty = self.structurally_resolve(base_ty);
        let mut current = base_ty;
        let mut derefs = 0;
        loop {
            match self.kind(current) {
                TyKind::Ref(_, pointee, _) => {
                    current = pointee;
                    derefs += 1;
                }
                TyKind::Adt(AdtId::Struct(id), substs) => {
                    let owner = FieldOwner::Struct(id);
                    match self.field_index(owner, name) {
                        Some(index) => {
                            self.check_field_visible(name_range, owner, index, name);
                            self.record_derefs(base, derefs);
                            self.results.field_indices.insert(expr, index);
                            return self.field_ty(owner, index, substs, name_range);
                        }
                        None => break,
                    }
                }
                TyKind::Tuple(list) => {
                    let tys = self.cx.interner.tys(list).to_vec();
                    match name
                        .as_str()
                        .parse::<usize>()
                        .ok()
                        .and_then(|index| tys.get(index).map(|&ty| (index, ty)))
                    {
                        Some((index, ty)) => {
                            self.record_derefs(base, derefs);
                            self.results.field_indices.insert(expr, index);
                            return ty;
                        }
                        None => break,
                    }
                }
                TyKind::Error => return current,
                TyKind::Infer(InferTy::Ty(_)) => {
                    self.error(
                        name_range,
                        Code::Inference,
                        "type annotations needed: the type of this value is not known here",
                    );
                    return self.cx.interner.error();
                }
                _ => break,
            }
        }
        let message = format!("no field `{name}` on type `{}`", self.display(base_ty));
        self.error(name_range, Code::Unresolved, message);
        self.cx.interner.error()
    }

    fn record_derefs(&mut self, expr: ExprId, derefs: u32) {
        if derefs > 0 {
            self.results.adjustments.entry(expr).or_default().derefs = derefs;
        }
    }

    pub fn fields_of(&self, owner: FieldOwner) -> &Fields {
        match owner {
            FieldOwner::Struct(id) => &self.cx.hir.structs[id].fields,
            FieldOwner::Variant(id) => &self.cx.hir.variants[id].fields,
        }
    }

    pub fn field_index(&self, owner: FieldOwner, name: &Name) -> Option<usize> {
        match self.fields_of(owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => {
                fields.iter().position(|f| f.name == *name)
            }
            Fields::Unit => None,
        }
    }

    /// The type of a field for the given arguments of its struct or enum,
    /// normalized for the code at `range`.
    pub fn field_ty(
        &mut self,
        owner: FieldOwner,
        index: usize,
        substs: Substs,
        range: TextRange,
    ) -> Ty {
        let ty = self.cx.items.fields[&owner][index];
        let ty = subst(&mut self.cx.interner, ty, substs);
        let ty = self.erase_regions(ty);
        self.normalize(ty, range)
    }

    /// [`Self::field_ty`] once the body's types are final: associated types
    /// are normalized as far as possible, and nothing more is required.
    pub fn final_field_ty(&mut self, owner: FieldOwner, index: usize, substs: Substs) -> Ty {
        let ty = self.cx.items.fields[&owner][index];
        let ty = subst(&mut self.cx.interner, ty, substs);
        let ty = self.erase_regions(ty);
        self.solver().normalize(ty, 0).0
    }

    pub fn check_field_visible(
        &mut self,
        range: TextRange,
        owner: FieldOwner,
        index: usize,
        name: &Name,
    ) {
        let vis = self.cx.resolutions.field_visibilities[&owner][index];
        if !vis.is_accessible_from(self.cx.hir, self.module) {
            self.error(range, Code::Private, format!("field `{name}` is private"));
        }
    }

    /// The struct or variant named by the path of a struct literal or
    /// pattern. Returns `None` after reporting an error.
    pub fn named_struct(&mut self, range: TextRange, path: &Path) -> Option<Named> {
        let res = self.body.path_res(path)?;
        if res.unresolved_segments > 0 {
            return match self.type_relative(range, path, res)? {
                TypeRelative::Variant(id, substs) => Some(self.variant_named(id, substs)),
                TypeRelative::Item(..) | TypeRelative::TraitItem(..) => {
                    let message = "expected a struct or variant, found an associated item";
                    self.error(range, Code::WrongKind, message);
                    None
                }
            };
        }
        let hir = self.cx.hir;
        let last = path.segments.len() - 1;
        let (owner, adt, is_variant, name, args) = match res.base {
            Res::Def(DefId::Struct(id)) => {
                self.check_segment_args(path, &[last]);
                (
                    FieldOwner::Struct(id),
                    AdtId::Struct(id),
                    false,
                    hir.structs[id].name.to_string(),
                    path.segments[last].args.as_ref(),
                )
            }
            Res::Def(DefId::Variant(id)) => {
                let parent = hir.variants[id].parent;
                let name = format!("{}::{}", hir.enums[parent].name, hir.variants[id].name);
                let args = self.variant_args(path);
                (
                    FieldOwner::Variant(id),
                    AdtId::Enum(parent),
                    true,
                    name,
                    args,
                )
            }
            Res::Def(DefId::TypeAlias(_)) | Res::SelfTy(SelfTyOf::Impl(_)) => {
                let ty = match res.base {
                    Res::Def(DefId::TypeAlias(id)) => {
                        self.check_segment_args(path, &[last]);
                        let args = path.segments[last].args.as_ref();
                        let owner = GenericOwner::TypeAlias(id);
                        let substs = self.path_substs(owner, args, range, None);
                        let ty = self.cx.alias_ty(id);
                        bluing_ty::fold::subst(&mut self.cx.interner, ty, substs)
                    }
                    Res::SelfTy(SelfTyOf::Impl(id)) => {
                        self.check_segment_args(path, &[]);
                        self.cx.impl_self_ty(id)
                    }
                    _ => unreachable!("matched above"),
                };
                let ty = self.erase_regions(ty);
                self.register_wf(ty, range);
                return match self.kind(ty) {
                    TyKind::Adt(AdtId::Struct(id), substs) => Some(Named {
                        ty,
                        owner: FieldOwner::Struct(id),
                        substs,
                        is_variant: false,
                        name: hir.structs[id].name.to_string(),
                    }),
                    TyKind::Error => None,
                    _ => {
                        let message = format!("expected a struct, found `{}`", self.display(ty));
                        self.error(range, Code::WrongKind, message);
                        None
                    }
                };
            }
            // Anything else was reported during name resolution.
            _ => return None,
        };
        let generic_owner = match adt {
            AdtId::Struct(id) => GenericOwner::Struct(id),
            AdtId::Enum(id) => GenericOwner::Enum(id),
        };
        let substs = self.path_substs(generic_owner, args, range, None);
        self.register_predicates(generic_owner, substs, range);
        let ty = self.intern(TyKind::Adt(adt, substs));
        Some(Named {
            ty,
            owner,
            substs,
            is_variant,
            name,
        })
    }

    /// Requires the constructor of a tuple struct named by `Self` to be
    /// visible: it is only as visible as its least visible field. Name
    /// resolution checks this for constructors named by path.
    pub fn check_self_ctor_visible(&mut self, range: TextRange, id: StructId) {
        let owner = FieldOwner::Struct(id);
        let hir = self.cx.hir;
        let visible = self.cx.resolutions.field_visibilities[&owner]
            .iter()
            .all(|vis| vis.is_accessible_from(hir, self.module));
        if !visible {
            let message = format!(
                "tuple struct constructor `{}` is private",
                hir.structs[id].name
            );
            self.error(range, Code::Private, message);
        }
    }

    /// A variant of an enum with the given arguments.
    pub fn variant_named(&mut self, id: VariantId, substs: Substs) -> Named {
        let hir = self.cx.hir;
        let parent = hir.variants[id].parent;
        Named {
            ty: self.intern(TyKind::Adt(AdtId::Enum(parent), substs)),
            owner: FieldOwner::Variant(id),
            substs,
            is_variant: true,
            name: format!("{}::{}", hir.enums[parent].name, hir.variants[id].name),
        }
    }

    pub fn check_struct_literal(
        &mut self,
        expr: ExprId,
        path: &Path,
        fields: &[FieldInit],
        base: Option<ExprId>,
    ) -> Ty {
        let range = self.expr_range(expr);
        let Some(named) = self.named_struct(path.range, path) else {
            for field in fields {
                self.check_expr(field.value);
            }
            if let Some(base) = base {
                self.check_expr(base);
            }
            return self.cx.interner.error();
        };
        self.results.struct_owners.insert(expr, named.owner);
        let field_count = match self.fields_of(named.owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
            Fields::Unit => 0,
        };
        let mut seen = vec![false; field_count];
        for field in fields {
            match self.field_index(named.owner, &field.name) {
                Some(index) => {
                    if seen[index] {
                        let message = format!("field `{}` is specified more than once", field.name);
                        self.error(field.range, Code::Duplicate, message);
                    }
                    seen[index] = true;
                    self.check_field_visible(field.range, named.owner, index, &field.name);
                    let ty = self.field_ty(named.owner, index, named.substs, field.range);
                    self.check_expr_coercible(field.value, ty);
                }
                None => {
                    let message = format!("`{}` has no field named `{}`", named.name, field.name);
                    self.error(field.range, Code::Unresolved, message);
                    self.check_expr(field.value);
                }
            }
        }
        match base {
            Some(base) if named.is_variant => {
                let message =
                    "functional update syntax (`..base`) requires a struct, not an enum variant";
                self.error(self.expr_range(base), Code::WrongKind, message);
                self.check_expr(base);
            }
            Some(base) => {
                self.check_expr_coercible(base, named.ty);
                // Fields taken from the base must be visible too.
                for index in (0..field_count).filter(|&i| !seen[i]) {
                    let name = self.field_name(named.owner, index);
                    self.check_field_visible(range, named.owner, index, &name);
                }
            }
            None => {
                let missing: Vec<String> = (0..field_count)
                    .filter(|&i| !seen[i])
                    .map(|i| format!("`{}`", self.field_name(named.owner, i)))
                    .collect();
                if !missing.is_empty() {
                    let message = format!(
                        "missing fields {} in initializer of `{}`",
                        missing.join(", "),
                        named.name
                    );
                    self.error(range, Code::MissingFields, message);
                }
            }
        }
        named.ty
    }

    pub fn field_name(&self, owner: FieldOwner, index: usize) -> Name {
        match self.fields_of(owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields[index].name.clone(),
            Fields::Unit => unreachable!("unit structs have no fields"),
        }
    }
}
