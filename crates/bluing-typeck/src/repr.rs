//! What `repr` hints need of the types they are on, as rustc 1.98 checks
//! it: no hint on an enum without variants (E0084), one variant for a
//! `repr(transparent)` enum (E0731), and at most one field that is not
//! trivial for `repr(transparent)` (E0690). A trivial field is a
//! zero-sized type of alignment 1 that holds no `repr(C)` type and no type
//! of another crate with private fields (either may not stay zero-sized).

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::hir::{Fields, RawVisibility, Repr};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{CrateId, GenericOwner, ModuleId};
use bluing_ty::ty::{AdtId, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::body_env::BodyEnv;
use crate::facts::{adt_field_owners, field_count};

pub fn check(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[CrateId]) {
    let hir = cx.hir;
    for (id, s) in hir.structs.iter() {
        if crates.contains(&hir.modules[s.module].krate) && s.repr.transparent {
            let owner = GenericOwner::Struct(id);
            check_transparent(cx, consts, AdtId::Struct(id), owner, s.module, s.loc);
        }
    }
    for (id, e) in hir.enums.iter() {
        if !crates.contains(&hir.modules[e.module].krate) {
            continue;
        }
        let Repr {
            range: Some(range),
            transparent,
            ..
        } = e.repr
        else {
            continue;
        };
        if e.variants.is_empty() {
            let message = "unsupported representation for zero-variant enum";
            push(cx, e.loc.file, range, message.to_owned());
        } else if transparent && e.variants.len() != 1 {
            let message = format!(
                "transparent enum needs exactly one variant, but has {}",
                e.variants.len()
            );
            push(cx, e.loc.file, e.loc.range, message);
        } else if transparent {
            let owner = GenericOwner::Enum(id);
            check_transparent(cx, consts, AdtId::Enum(id), owner, e.module, e.loc);
        }
    }
}

fn check_transparent(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    adt: AdtId,
    owner: GenericOwner,
    module: ModuleId,
    loc: bluing_hir::hir::Loc,
) {
    let mut env = BodyEnv::for_item(cx, owner, module);
    let identity = cx.identity_substs(owner);
    let field_owner = adt_field_owners(cx.hir, adt)[0];
    let mut non_trivial = 0;
    for index in 0..field_count(cx.hir, field_owner) {
        let ty = env.field_ty(cx, consts, field_owner, index, identity);
        let zst = env
            .layout_of(cx, consts, ty)
            .is_ok_and(|layout| layout.is_1zst());
        let krate = cx.hir.modules[module].krate;
        if !zst || unsuited(cx, consts, &mut env, ty, krate) {
            non_trivial += 1;
        }
    }
    if non_trivial >= 2 {
        let what = match adt {
            AdtId::Struct(_) => "struct",
            AdtId::Enum(_) => "enum",
        };
        let message = format!(
            "transparent {what} needs at most one non-trivial field, but has {non_trivial}"
        );
        push(cx, loc.file, loc.range, message);
    }
}

/// Whether `ty` holds a `repr(C)` type, or a type of another crate with
/// private fields.
fn unsuited(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    env: &mut BodyEnv,
    ty: Ty,
    krate: CrateId,
) -> bool {
    let ty = env.normalize(cx, consts, ty);
    match cx.interner.kind(ty).clone() {
        TyKind::Tuple(list) => {
            let tys = cx.interner.tys(list).to_vec();
            tys.into_iter()
                .any(|ty| unsuited(cx, consts, env, ty, krate))
        }
        TyKind::Array(element, _) => unsuited(cx, consts, env, element, krate),
        TyKind::Adt(adt, substs) => {
            let hir = cx.hir;
            let (repr, module) = match adt {
                AdtId::Struct(id) => (hir.structs[id].repr, hir.structs[id].module),
                AdtId::Enum(id) => (hir.enums[id].repr, hir.enums[id].module),
            };
            let owners = adt_field_owners(hir, adt);
            let external = hir.modules[module].krate != krate;
            let private_fields = owners.iter().any(|&owner| {
                fields_of(cx, owner)
                    .iter()
                    .any(|field| field.vis != RawVisibility::Public)
            });
            if (external && private_fields && matches!(adt, AdtId::Struct(_))) || repr.c {
                return true;
            }
            owners.into_iter().any(|owner| {
                (0..field_count(cx.hir, owner)).any(|index| {
                    let field = env.field_ty(cx, consts, owner, index, substs);
                    unsuited(cx, consts, env, field, krate)
                })
            })
        }
        _ => false,
    }
}

fn fields_of<'h>(cx: &TyCx<'h>, owner: FieldOwner) -> &'h [bluing_hir::hir::Field] {
    let fields = match owner {
        FieldOwner::Struct(id) => &cx.hir.structs[id].fields,
        FieldOwner::Variant(id) => &cx.hir.variants[id].fields,
    };
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields,
        Fields::Unit => &[],
    }
}

fn push(cx: &mut TyCx<'_>, file: bluing_base::FileId, range: TextRange, message: String) {
    cx.diagnostics
        .push(Diagnostic::new(file, range, Code::Attribute, message));
}
