//! Function instances: a function, constructor or shim with its generic
//! arguments, as rustc's `Instance`, resolved from what MIR calls once the
//! types are known (rustc's `Instance::expect_resolve`).

use bluing_hir::FnId;
use bluing_hir::hir::Container;
use bluing_ty::ty::{CallableId, GenericArg, Region, Substs, Ty, TyKind};
use bluing_typeck::FnResolution;

use crate::interpret::Evaluator;

/// What an instance's code is (rustc's `InstanceKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InstanceDef {
    /// A function's own body, or a constructor's.
    Item(CallableId),
    /// `Clone::clone` (the function) of a type whose `Clone` the compiler
    /// provides (a tuple, a function item), as rustc's `CloneShim`.
    CloneShim(FnId, Ty),
    /// A `std` function the compiler provides, written without a body.
    Intrinsic(FnId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instance {
    pub def: InstanceDef,
    pub substs: Substs,
}

/// Valid Rust whose instance Bluing cannot compile yet: the message.
pub struct NotSupported(pub String);

impl Instance {
    pub fn mono(callable: CallableId, substs: Substs) -> Instance {
        Instance {
            def: InstanceDef::Item(callable),
            substs,
        }
    }

    /// The function the instance is of, if it is one's.
    pub fn fn_id(&self) -> Option<FnId> {
        match self.def {
            InstanceDef::Item(CallableId::Fn(id))
            | InstanceDef::CloneShim(id, _)
            | InstanceDef::Intrinsic(id) => Some(id),
            InstanceDef::Item(_) => None,
        }
    }
}

/// Whether `id` is an intrinsic: a `std` function marked `#[lang]` and
/// written without a body, which the compiler provides.
pub fn is_intrinsic(ev: &Evaluator<'_, '_>, id: FnId) -> bool {
    ev.cx.hir.functions[id].is_intrinsic()
}

/// Whether `instance` is of a function the host provides, a wasm import
/// (rustc's foreign items, which are not code generated locally).
pub fn is_foreign(ev: &Evaluator<'_, '_>, instance: Instance) -> bool {
    matches!(instance.def, InstanceDef::Item(CallableId::Fn(id))
        if ev.cx.hir.functions[id].foreign.is_some())
}

/// The instance a call of `callable` with `substs` (fully known) runs.
pub fn resolve(
    ev: &mut Evaluator<'_, '_>,
    callable: CallableId,
    substs: Substs,
) -> Result<Instance, NotSupported> {
    let CallableId::Fn(id) = callable else {
        return Ok(Instance::mono(callable, substs));
    };
    if is_intrinsic(ev, id) {
        return Ok(Instance {
            def: InstanceDef::Intrinsic(id),
            substs,
        });
    }
    match ev.env.resolve_fn(ev.cx, ev.q, id, substs) {
        // Resolution unifies with an impl's lifetimes: erased, as rustc's
        // `Instance::try_resolve` gives them.
        FnResolution::Item(id, substs) => {
            let substs = erase_substs(ev, substs);
            Ok(Instance::mono(CallableId::Fn(id), substs))
        }
        FnResolution::Builtin => {
            // Only `Clone` of the traits with built-in impls has methods.
            let Container::Trait(trait_id) = ev.cx.hir.functions[id].container else {
                unreachable!("a built-in impl is of a trait")
            };
            assert_eq!(Some(trait_id), ev.cx.lang_trait("clone"));
            let GenericArg::Ty(self_ty) = ev.cx.interner.args(substs)[0] else {
                unreachable!("a trait's first argument is its `Self` type")
            };
            // rustc's `resolve_associated_item` for a built-in `Clone`: a
            // `Copy` type's, or a tuple's, is the clone shim.
            let is_copy = ev.env.is_copy(ev.cx, ev.q, self_ty);
            if is_copy || matches!(ev.cx.interner.kind(self_ty), TyKind::Tuple(_)) {
                return Ok(Instance {
                    def: InstanceDef::CloneShim(id, self_ty),
                    substs,
                });
            }
            // Rust's core implements `Clone` for an array of a type that is
            // not `Copy`; Bluing's `std` does not yet.
            Err(NotSupported(format!(
                "`Clone` for `{}` waits for the standard library",
                ev.cx.display(self_ty, None)
            )))
        }
        FnResolution::Unknown => Err(NotSupported(format!(
            "calling `{}` where the standard library lacks the impl",
            ev.cx.hir.functions[id].name
        ))),
    }
}

/// `ty` with `substs` for its parameters, its associated types normalized
/// and its lifetimes erased (rustc's
/// `instantiate_mir_and_normalize_erasing_regions`): MIR's types keep
/// type checking's region variables, which code generation and instances
/// do not tell apart.
pub fn monomorphize(ev: &mut Evaluator<'_, '_>, ty: Ty, substs: Substs) -> Ty {
    let ty = bluing_ty::fold::subst(&mut ev.cx.interner, ty, substs);
    let ty = ev.env.normalize(ev.cx, ev.q, ty);
    bluing_ty::fold::erase_regions(&mut ev.cx.interner, ty)
}

/// `args` with `substs` for their parameters, as [`monomorphize`].
pub fn monomorphize_substs(ev: &mut Evaluator<'_, '_>, args: Substs, substs: Substs) -> Substs {
    let args = bluing_ty::fold::subst_substs(&mut ev.cx.interner, args, substs);
    let args: Vec<GenericArg> = (ev.cx.interner.args(args).to_vec().into_iter())
        .map(|arg| match arg {
            GenericArg::Ty(ty) => GenericArg::Ty(ev.env.normalize(ev.cx, ev.q, ty)),
            other => other,
        })
        .collect();
    let args = ev.cx.interner.substs(args);
    erase_substs(ev, args)
}

/// `substs` with every lifetime erased.
fn erase_substs(ev: &mut Evaluator<'_, '_>, substs: Substs) -> Substs {
    let args: Vec<GenericArg> = (ev.cx.interner.args(substs).to_vec().into_iter())
        .map(|arg| match arg {
            GenericArg::Ty(ty) => {
                GenericArg::Ty(bluing_ty::fold::erase_regions(&mut ev.cx.interner, ty))
            }
            GenericArg::Region(_) => GenericArg::Region(Region::Erased),
            other => other,
        })
        .collect();
    ev.cx.interner.substs(args)
}
