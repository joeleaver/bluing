//! Paths of functions and constants, with their generic arguments, as
//! rustc prints them in MIR.

use bluing_hir::body::BodyOwner;
use bluing_hir::hir::Container;
use bluing_ty::fold::subst;
use bluing_ty::ty::{CallableId, Const, GenericArg, Substs, TyKind};

use super::Printer;

impl Printer<'_, '_> {
    /// The path of a function or constructor, as rustc prints it.
    pub(super) fn callable_path(&mut self, callable: CallableId, substs: Substs) -> String {
        match callable {
            CallableId::Fn(id) => {
                let f = &self.cx.hir.functions[id];
                let name = f.name.to_string();
                let container = f.container;
                let prefix = self.container_prefix(container, substs);
                let own_start = match container {
                    Container::Module(_) => 0,
                    _ => self.parent_count(container),
                };
                format!("{prefix}{name}{}", self.args(substs, own_start))
            }
            CallableId::StructCtor(id) => {
                let name = self.cx.hir.structs[id].name.to_string();
                format!("{name}{}", self.args(substs, 0))
            }
            CallableId::VariantCtor(id) => {
                let variant = &self.cx.hir.variants[id];
                let parent = self.cx.hir.enums[variant.parent].name.to_string();
                format!("{parent}{}::{}", self.args(substs, 0), variant.name)
            }
        }
    }

    /// The path of the function, constant or static that owns a body,
    /// with the body's generic arguments `substs`.
    pub(super) fn owner_path(&mut self, owner: BodyOwner, substs: Substs) -> String {
        match owner {
            BodyOwner::Fn(id) => self.callable_path(CallableId::Fn(id), substs),
            BodyOwner::Const(id) => {
                let c = &self.cx.hir.consts[id];
                let name = c
                    .name
                    .as_ref()
                    .map_or("_".to_owned(), |name| name.to_string());
                let prefix = self.container_prefix(c.container, substs);
                format!("{prefix}{name}")
            }
            BodyOwner::Static(id) => self.cx.hir.statics[id].name.to_string(),
            BodyOwner::AnonConst(_) => crate::check_consts::owner_name(self.cx, owner),
        }
    }

    /// How many generic parameters the container of an associated item
    /// has, its own and `Self`.
    fn parent_count(&self, container: Container) -> usize {
        let owner = match container {
            Container::Module(_) => return 0,
            Container::Trait(t) => bluing_hir::GenericOwner::Trait(t),
            Container::Impl(i) => bluing_hir::GenericOwner::Impl(i),
        };
        bluing_ty::generics::generics_of(self.cx.hir, owner)
            .params
            .len()
    }

    /// `Type::`, `<Type as Trait>::` or nothing, before an item's name.
    pub(super) fn container_prefix(&mut self, container: Container, substs: Substs) -> String {
        match container {
            Container::Module(_) => String::new(),
            Container::Trait(t) => {
                let args = self.cx.interner.args(substs).to_vec();
                let self_ty = match args.first() {
                    Some(GenericArg::Ty(ty)) => self.ty(*ty),
                    _ => "Self".to_owned(),
                };
                let count = self.parent_count(container);
                let trait_substs = self.cx.interner.substs(args[..count].to_vec());
                let trait_args = self.trait_args(t, trait_substs);
                format!(
                    "<{self_ty} as {}{trait_args}>::",
                    self.cx.hir.traits[t].name
                )
            }
            Container::Impl(i) => {
                let self_ty = self.cx.items.impl_self_tys[i];
                let self_ty = subst(&mut self.cx.interner, self_ty, substs);
                let inherent_prefix = match *self.cx.interner.kind(self_ty) {
                    // A value path: `S::<T>::`.
                    TyKind::Adt(adt, adt_substs) => {
                        format!("{}{}::", self.cx.adt_name(adt), self.args(adt_substs, 0))
                    }
                    _ => format!("<{}>::", self.ty(self_ty)),
                };
                let self_ty = self.ty(self_ty);
                match self.cx.impl_trait_refs.get(i).copied() {
                    Some(trait_ref) => {
                        let trait_substs = bluing_ty::fold::subst_substs(
                            &mut self.cx.interner,
                            trait_ref.substs,
                            substs,
                        );
                        let trait_args = self.trait_args(trait_ref.trait_id, trait_substs);
                        let name = &self.cx.hir.traits[trait_ref.trait_id].name;
                        format!("<{self_ty} as {name}{trait_args}>::")
                    }
                    None => inherent_prefix,
                }
            }
        }
    }

    /// `<A, B>` for a trait's arguments after `Self`, leaving out those at
    /// the end that are their parameter's default, as rustc prints them.
    fn trait_args(&mut self, trait_id: bluing_hir::TraitId, substs: Substs) -> String {
        let args = self.cx.interner.args(substs).to_vec();
        let mut shown = args.len();
        while shown > 1 {
            let id = bluing_hir::GenericParamId {
                owner: bluing_hir::GenericOwner::Trait(trait_id),
                index: (shown - 2) as u32,
            };
            let default = match self.cx.items.param_defaults.get(&id).copied() {
                Some(GenericArg::Ty(ty)) => {
                    GenericArg::Ty(subst(&mut self.cx.interner, ty, substs))
                }
                Some(other) => other,
                None => break,
            };
            if default != args[shown - 1] {
                break;
            }
            shown -= 1;
        }
        self.arg_list(&args[1.min(shown)..shown])
    }

    /// `::<A, B>` for the arguments of `substs` from `start`, or nothing.
    pub(super) fn args(&self, substs: Substs, start: usize) -> String {
        let args = self.cx.interner.args(substs).to_vec();
        let list = self.arg_list(args.get(start..).unwrap_or(&[]));
        if list.is_empty() {
            list
        } else {
            format!("::{list}")
        }
    }

    /// `<A, B>` for the type and const arguments, or nothing.
    fn arg_list(&self, args: &[GenericArg]) -> String {
        let shown: Vec<String> = args
            .iter()
            .filter_map(|arg| match arg {
                GenericArg::Ty(ty) => Some(self.ty(*ty)),
                GenericArg::Const(Const::Value(value)) => Some(value.to_string()),
                GenericArg::Const(Const::Param(index)) => Some(
                    self.generics
                        .and_then(|g| g.name(*index))
                        .map_or_else(|| format!("#{}", index.0), |name| name.to_string()),
                ),
                GenericArg::Const(_) | GenericArg::Region(_) => None,
            })
            .collect();
        if shown.is_empty() {
            String::new()
        } else {
            format!("<{}>", shown.join(", "))
        }
    }
}
