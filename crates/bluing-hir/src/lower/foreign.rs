//! `extern` blocks, which only `std` may write (library mode): the
//! functions the host provides, as Rust's `std` declares its WASI imports.

use bluing_syntax::ra_ap_syntax::ast;

use super::{Collector, ModCtx, VisRule};
use crate::hir::{Container, ForeignFn, ModuleItem};

/// The wasm import module of a block without `#[link(wasm_import_module)]`
/// (rustc's default).
const DEFAULT_IMPORT_MODULE: &str = "env";

impl Collector<'_> {
    /// Lowers the functions of `block` into the current module. The subset
    /// check allowed only `unsafe extern "C"` blocks of functions.
    pub(super) fn extern_block(&mut self, ctx: &ModCtx<'_>, block: &ast::ExternBlock) {
        let module = super::attrs::wasm_import_module(block)
            .unwrap_or_else(|| DEFAULT_IMPORT_MODULE.to_owned());
        let items = block
            .extern_item_list()
            .into_iter()
            .flat_map(|list| list.extern_items());
        for item in items {
            let ast::ExternItem::Fn(it) = item else {
                continue;
            };
            let foreign = ForeignFn {
                module: module.clone(),
            };
            let container = Container::Module(ctx.module);
            if let Some(id) = self.function(ctx, &it, container, VisRule::Allowed, Some(foreign)) {
                self.hir.modules[ctx.module].items.push(ModuleItem::Fn(id));
            }
        }
    }
}
