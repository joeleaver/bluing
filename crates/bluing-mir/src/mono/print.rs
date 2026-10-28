//! Mono items printed as rustc prints them (`-Zprint-mono-items`, and its
//! diagnostics): items by their paths (the script's without a crate name,
//! the standard library's from `std`), impls' items qualified by the type
//! and trait (`<S as Tr>::f`) or, for an impl beside neither, by
//! `<impl Tr for S>` in its module, with the instance's generic arguments.

use bluing_hir::hir::Container;
use bluing_hir::{CrateKind, GenericOwner, ImplId, ModuleId, TraitId};
use bluing_ty::TyCx;
use bluing_ty::generics::generics_of;
use bluing_ty::ty::{AdtId, CallableId, Const, GenericArg, Mutability, Substs, Ty, TyKind};

use super::collector::MonoItem;
use super::instance::{Instance, InstanceDef};

/// `fn PATH` or `static PATH`.
pub fn mono_item(cx: &mut TyCx<'_>, item: MonoItem) -> String {
    Printer {
        cx,
        depth: 0,
        limit: None,
    }
    .mono_item(item)
}

/// An instance's name, its types shown `limit` levels deep at most (the
/// rest as `...`), as rustc shortens long names in diagnostics.
pub fn instance_short(cx: &mut TyCx<'_>, instance: Instance, limit: usize) -> String {
    Printer {
        cx,
        depth: 0,
        limit: Some(limit),
    }
    .instance(instance)
}

pub fn instance(cx: &mut TyCx<'_>, instance: Instance) -> String {
    Printer {
        cx,
        depth: 0,
        limit: None,
    }
    .instance(instance)
}

struct Printer<'p, 'a> {
    cx: &'p mut TyCx<'a>,
    depth: usize,
    limit: Option<usize>,
}

impl Printer<'_, '_> {
    fn mono_item(&mut self, item: MonoItem) -> String {
        match item {
            MonoItem::Fn(instance) => format!("fn {}", self.instance(instance)),
            MonoItem::Static(id) => {
                let s = &self.cx.hir.statics[id];
                format!("static {}", self.path_in(s.module, s.name.as_str()))
            }
        }
    }

    fn instance(&mut self, instance: Instance) -> String {
        let hir = self.cx.hir;
        let substs = instance.substs;
        match instance.def {
            InstanceDef::Item(CallableId::Fn(id)) | InstanceDef::Intrinsic(id) => {
                let function = &hir.functions[id];
                let own = self.own_args(GenericOwner::Fn(id), substs);
                let name = format!("{}{own}", function.name);
                match function.container {
                    Container::Module(module) => self.path_in(module, &name),
                    Container::Trait(trait_id) => {
                        let self_ty = self.arg_ty(substs, 0);
                        let self_ty = self.ty(self_ty);
                        let trait_path = self.trait_path(trait_id, substs);
                        format!("<{self_ty} as {trait_path}>::{name}")
                    }
                    Container::Impl(impl_id) => {
                        format!("{}::{name}", self.impl_path(impl_id, substs))
                    }
                }
            }
            InstanceDef::Item(CallableId::StructCtor(id)) => {
                let s = &hir.structs[id];
                let args = self.turbofish(substs);
                self.path_in(s.module, &format!("{}{args}", s.name))
            }
            InstanceDef::Item(CallableId::VariantCtor(id)) => {
                let variant = &hir.variants[id];
                let e = &hir.enums[variant.parent];
                let args = self.turbofish(substs);
                self.path_in(e.module, &format!("{}{args}::{}", e.name, variant.name))
            }
            InstanceDef::CloneShim(id, self_ty) => {
                let Container::Trait(trait_id) = hir.functions[id].container else {
                    unreachable!("a clone shim is `Clone::clone`'s")
                };
                let shown = self.ty(self_ty);
                let trait_path = self.trait_path(trait_id, substs);
                let name = &hir.functions[id].name;
                format!("<{shown} as {trait_path}>::{name} - shim({shown})")
            }
        }
    }

    /// An impl as a path's prefix, for the instance's `substs` (which start
    /// with the impl's).
    fn impl_path(&mut self, impl_id: ImplId, substs: Substs) -> String {
        let hir = self.cx.hir;
        let impl_len = generics_of(hir, GenericOwner::Impl(impl_id)).params.len();
        let impl_substs = self
            .cx
            .interner
            .substs(self.cx.interner.args(substs)[..impl_len].to_vec());
        let self_ty = self.cx.impl_self_ty(impl_id);
        let self_ty = bluing_ty::fold::subst(&mut self.cx.interner, self_ty, impl_substs);
        let trait_ref = self.cx.impl_trait_ref(impl_id);
        let module = hir.impls[impl_id].module;
        let in_self_mod = self.characteristic_module(self_ty) == Some(module);
        let in_trait_mod = trait_ref.is_some_and(|t| hir.traits[t.trait_id].module == module);
        let trait_shown = trait_ref.map(|t| {
            let substs =
                bluing_ty::fold::subst_substs(&mut self.cx.interner, t.substs, impl_substs);
            self.trait_path(t.trait_id, substs)
        });
        if !in_self_mod && !in_trait_mod {
            let shown = self.ty(self_ty);
            let inner = match trait_shown {
                Some(trait_path) => format!("<impl {trait_path} for {shown}>"),
                None => format!("<impl {shown}>"),
            };
            return self.path_in(module, &inner);
        }
        match trait_shown {
            Some(trait_path) => format!("<{} as {trait_path}>", self.ty(self_ty)),
            None => self.path_ty(self_ty),
        }
    }

    /// The module of the definition a type is named after, if any (rustc's
    /// `characteristic_def_id_of_type`, for what Bluing has).
    fn characteristic_module(&mut self, ty: Ty) -> Option<ModuleId> {
        match self.cx.interner.kind(ty) {
            TyKind::Adt(AdtId::Struct(id), _) => Some(self.cx.hir.structs[*id].module),
            TyKind::Adt(AdtId::Enum(id), _) => Some(self.cx.hir.enums[*id].module),
            TyKind::Ref(_, inner, _)
            | TyKind::RawPtr(inner, _)
            | TyKind::Array(inner, _)
            | TyKind::Slice(inner) => self.characteristic_module(*inner),
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(*list).to_vec();
                tys.into_iter()
                    .find_map(|ty| self.characteristic_module(ty))
            }
            _ => None,
        }
    }

    /// `Trait` or `Trait<A, B>`, with the arguments after `Self`.
    fn trait_path(&mut self, trait_id: TraitId, substs: Substs) -> String {
        let t = &self.cx.hir.traits[trait_id];
        let len = generics_of(self.cx.hir, GenericOwner::Trait(trait_id))
            .params
            .len();
        let args = self.cx.interner.args(substs)[1..len].to_vec();
        let shown = self.args_list(&args, true);
        self.path_in(t.module, &format!("{}{shown}", t.name))
    }

    /// `name` in `module`: the script's modules without the crate's name.
    fn path_in(&mut self, module: ModuleId, name: &str) -> String {
        let hir = self.cx.hir;
        let mut parts = vec![name.to_owned()];
        let mut current = module;
        while let Some(parent) = hir.modules[current].parent {
            parts.push(
                hir.modules[current]
                    .name
                    .as_ref()
                    .expect("a named module")
                    .to_string(),
            );
            current = parent;
        }
        let krate = hir.modules[current].krate;
        if self.cx.graph[krate].kind == CrateKind::Library {
            parts.push(self.cx.graph[krate].name.to_string());
        }
        parts.reverse();
        parts.join("::")
    }

    /// The item's own generic arguments (types and constants), `::<..>`.
    fn own_args(&mut self, owner: GenericOwner, substs: Substs) -> String {
        let start = generics_of(self.cx.hir, owner).own_start as usize;
        let args = self.cx.interner.args(substs)[start..].to_vec();
        let args: Vec<GenericArg> = (args.into_iter())
            .filter(|arg| !matches!(arg, GenericArg::Region(_)))
            .collect();
        if args.is_empty() {
            return String::new();
        }
        format!("::{}", self.args_list(&args, false))
    }

    fn turbofish(&mut self, substs: Substs) -> String {
        let args = self.cx.interner.args(substs).to_vec();
        if args.is_empty() {
            String::new()
        } else {
            format!("::{}", self.args_list(&args, true))
        }
    }

    /// `<A, B>`; lifetimes, all erased, as `'_` where `with_regions`.
    fn args_list(&mut self, args: &[GenericArg], with_regions: bool) -> String {
        let shown: Vec<String> = (args.iter())
            .filter_map(|&arg| match arg {
                GenericArg::Ty(t) => Some(self.ty(t)),
                GenericArg::Region(_) => with_regions.then(|| "'_".to_owned()),
                GenericArg::Const(c) => Some(konst(c)),
            })
            .collect();
        if shown.is_empty() {
            String::new()
        } else {
            format!("<{}>", shown.join(", "))
        }
    }

    /// A type in a path: an ADT's arguments with a turbofish.
    fn path_ty(&mut self, t: Ty) -> String {
        match self.cx.interner.kind(t).clone() {
            TyKind::Adt(adt, substs) => {
                let (module, name) = self.adt_name(adt);
                let args = self.turbofish(substs);
                self.path_in(module, &format!("{name}{args}"))
            }
            _ => format!("<{}>", self.ty(t)),
        }
    }

    fn adt_name(&mut self, adt: AdtId) -> (ModuleId, String) {
        match adt {
            AdtId::Struct(id) => (
                self.cx.hir.structs[id].module,
                self.cx.hir.structs[id].name.to_string(),
            ),
            AdtId::Enum(id) => (
                self.cx.hir.enums[id].module,
                self.cx.hir.enums[id].name.to_string(),
            ),
        }
    }

    /// A type as rustc prints it, with erased lifetimes left out of
    /// references.
    fn ty(&mut self, t: Ty) -> String {
        if self.limit.is_some_and(|limit| self.depth >= limit) {
            return "...".to_owned();
        }
        self.depth += 1;
        let shown = self.ty_inner(t);
        self.depth -= 1;
        shown
    }

    fn ty_inner(&mut self, t: Ty) -> String {
        match self.cx.interner.kind(t).clone() {
            TyKind::Bool => "bool".to_owned(),
            TyKind::Char => "char".to_owned(),
            TyKind::Str => "str".to_owned(),
            TyKind::Never => "!".to_owned(),
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => self.cx.display(t, None),
            TyKind::Adt(adt, substs) => {
                let (module, name) = self.adt_name(adt);
                let args = self.cx.interner.args(substs).to_vec();
                let args = self.args_list(&args, true);
                self.path_in(module, &format!("{name}{args}"))
            }
            TyKind::Ref(_, inner, mutability) => {
                let mutability = if mutability == Mutability::Mut {
                    "mut "
                } else {
                    ""
                };
                format!("&{mutability}{}", self.ty(inner))
            }
            TyKind::RawPtr(inner, mutability) => {
                let mutability = if mutability == Mutability::Mut {
                    "mut"
                } else {
                    "const"
                };
                format!("*{mutability} {}", self.ty(inner))
            }
            TyKind::Array(inner, len) => format!("[{}; {}]", self.ty(inner), konst(len)),
            TyKind::Slice(inner) => format!("[{}]", self.ty(inner)),
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                let shown: Vec<String> = tys.into_iter().map(|t| self.ty(t)).collect();
                match shown.as_slice() {
                    [one] => format!("({one},)"),
                    _ => format!("({})", shown.join(", ")),
                }
            }
            TyKind::FnPtr(sig) => {
                let (inputs, output) = self.cx.interner.sig_parts(sig);
                let (inputs, output) = (inputs.to_vec(), output);
                self.fn_sig(&inputs, output)
            }
            TyKind::FnDef(callable, substs) => {
                let (inputs, output) = match callable {
                    CallableId::Fn(id) => {
                        let sig = self.cx.items.fn_sigs[id];
                        let (inputs, output) = self.cx.interner.sig_parts(sig);
                        (inputs.to_vec(), output)
                    }
                    _ => (Vec::new(), self.cx.interner.unit()),
                };
                let inputs: Vec<Ty> = (inputs.into_iter())
                    .map(|t| bluing_ty::fold::subst(&mut self.cx.interner, t, substs))
                    .collect();
                let output = bluing_ty::fold::subst(&mut self.cx.interner, output, substs);
                let name = self.instance(Instance::mono(callable, substs));
                format!("{} {{{name}}}", self.fn_sig(&inputs, output))
            }
            TyKind::Param(_) | TyKind::Alias(_) | TyKind::Infer(_) | TyKind::Error => {
                self.cx.display(t, None)
            }
        }
    }

    fn fn_sig(&mut self, inputs: &[Ty], output: Ty) -> String {
        let shown: Vec<String> = inputs.iter().map(|&t| self.ty(t)).collect();
        let mut sig = format!("fn({})", shown.join(", "));
        if !matches!(self.cx.interner.kind(output), TyKind::Tuple(list) if self.cx.interner.tys(*list).is_empty())
        {
            sig.push_str(&format!(" -> {}", self.ty(output)));
        }
        sig
    }

    fn arg_ty(&mut self, substs: Substs, index: usize) -> Ty {
        match self.cx.interner.args(substs)[index] {
            GenericArg::Ty(t) => t,
            other => unreachable!("argument {index} is {other:?}, not a type"),
        }
    }
}

fn konst(c: Const) -> String {
    match c {
        Const::Value(bits) => bits.to_string(),
        other => format!("{other:?}"),
    }
}
