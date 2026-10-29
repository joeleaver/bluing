//! Builds the THIR of small scripts for the tests.

// Each test binary uses only some of the helpers.
#![allow(dead_code)]

use bluing_hir::body::BodyOwner;
use bluing_hir::{
    Analysis, CrateData, CrateGraph, CrateKind, CrateType, MemoryProvider, Name, VfsPath,
};
use bluing_ty::ty::CallableId;

/// The crate type of a test program: an executable if its first line is
/// `// crate-type: bin` (which `tests/mono/rustc-mono.py` reads too), a
/// library otherwise.
pub fn crate_type_of(text: &str) -> CrateType {
    match text.lines().next() {
        Some("// crate-type: bin") => CrateType::Bin,
        _ => CrateType::Lib,
    }
}

pub fn analyze(text: &str) -> (Analysis, CrateGraph, bluing_hir::CrateId) {
    let mut provider = MemoryProvider::new();
    for (path, text) in bluing_std::files() {
        provider.insert(VfsPath::new(format!("{}/{path}", bluing_std::DIR)), *text);
    }
    provider.insert(VfsPath::new("/script/main.blu"), text);
    let mut graph = CrateGraph::new();
    let std = graph.add(CrateData {
        name: Name::new("std"),
        root: VfsPath::new(bluing_std::ROOT),
        kind: CrateKind::Library,
        deps: Vec::new(),
    });
    let script = graph.add(CrateData {
        name: Name::new("script"),
        root: VfsPath::new("/script/main.blu"),
        kind: CrateKind::Script {
            allow_unsafe: true,
            crate_type: crate_type_of(text),
        },
        deps: vec![std],
    });
    let analysis = bluing_hir::analyze(&graph, &provider).expect("roots exist");
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    (analysis, graph, script)
}

/// Type checks every body of `script` (evaluating the constants in types)
/// and checks its matches, which must find no errors.
pub fn check(
    cx: &mut bluing_ty::TyCx<'_>,
    lints: bluing_hir::lint::LintLevels,
    analysis: &Analysis,
    script: bluing_hir::CrateId,
) -> bluing_mir::Queries {
    let mut queries = bluing_mir::Queries::new(lints, &[script]);
    bluing_typeck::check_items(cx, &mut queries, &[script]);
    for &owner in analysis.bodies.keys() {
        let _ = queries.typeck(cx, owner);
    }
    for &owner in analysis.bodies.keys() {
        let _ = queries.check_match(cx, owner);
    }
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    assert!(queries.diagnostics.is_empty(), "{:?}", queries.diagnostics);
    queries
}

/// The THIR of function `name` in `text`, printed (with scope wrappers if
/// `scopes`).
pub fn thir_of(text: &str, name: &str, scopes: bool) -> String {
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let (id, _) = analysis
        .hir
        .functions
        .iter()
        .find(|(_, f)| f.name.as_str() == name)
        .expect("the function exists");
    let owner = BodyOwner::Fn(id);
    let thir = queries
        .thir_body(&mut cx, owner)
        .expect("the function is the script's");
    bluing_mir::thir::print(&thir.thir, thir.root, &cx, scopes)
}

/// The MIR of function `name` in `text`, validated and printed.
pub fn mir_of(text: &str, name: &str) -> String {
    if let Some(path) = name.strip_suffix("-{constructor#0}") {
        return ctor_mir_of(text, path);
    }
    with_mir(text, name, |cx, queries, env, mir| {
        let printed = bluing_mir::mir::print_body(mir, cx, Some(env.generics()));
        let problems = bluing_mir::mir::validate(mir, cx, queries, env);
        assert!(problems.is_empty(), "{problems:#?}\n{printed}");
        printed
    })
}

/// The MIR of the constructor of the struct or variant at `path`, as
/// rustc's dumps name it (`S`, `E-V`), validated and printed.
fn ctor_mir_of(text: &str, path: &str) -> String {
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let hir = &analysis.hir;
    let ctor = match path.split_once('-') {
        Some((parent, name)) => {
            let (id, _) = (hir.variants.iter())
                .find(|(_, v)| {
                    v.name.as_str() == name && hir.enums[v.parent].name.as_str() == parent
                })
                .expect("the variant exists");
            CallableId::VariantCtor(id)
        }
        None => {
            let (id, _) = (hir.structs.iter())
                .find(|(_, s)| s.name.as_str() == path)
                .expect("the struct exists");
            CallableId::StructCtor(id)
        }
    };
    let mut ev = bluing_mir::interpret::Evaluator::new(&mut cx, &mut queries);
    let body = bluing_mir::mono::shim::build_adt_ctor(&mut ev, ctor);
    drop(ev);
    let mut env = body.owner.env(&mut cx);
    let printed = bluing_mir::mir::print_body(&body, &mut cx, Some(env.generics()));
    let problems = bluing_mir::mir::validate(&body, &mut cx, &mut queries, &mut env);
    assert!(problems.is_empty(), "{problems:#?}\n{printed}");
    printed
}

/// The built MIR of the item named `name` in `text` (before simplifying
/// it), with what it was built in, for `f`.
pub fn with_mir<R>(
    text: &str,
    name: &str,
    f: impl FnOnce(
        &mut bluing_ty::TyCx<'_>,
        &mut bluing_mir::Queries,
        &mut bluing_typeck::BodyEnv,
        &bluing_mir::mir::Body,
    ) -> R,
) -> R {
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let owner = body_owner(&cx, &analysis, name);
    let thir = queries
        .thir_body(&mut cx, owner)
        .expect("the item is the script's");
    let body = &analysis.bodies[&owner];
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let (tree, root) = (&thir.scopes, thir.root);
    let mir = bluing_mir::build_mir(
        &mut cx,
        &mut queries,
        &mut env,
        body,
        &thir.thir,
        root,
        tree,
    );
    f(&mut cx, &mut queries, &mut env, &mir)
}

/// The function, constant or static named `name`, or the anonymous
/// constant named as rustc's MIR dumps name it (`f-{constant#0}`).
fn body_owner(cx: &bluing_ty::TyCx<'_>, analysis: &Analysis, name: &str) -> BodyOwner {
    if name.contains("{constant#") {
        return (analysis.anon_consts.iter())
            .map(|(id, _)| BodyOwner::AnonConst(id))
            .find(|&owner| {
                bluing_mir::check_consts::owner_name(cx, owner).replace("::", "-") == name
            })
            .expect("the anonymous constant exists");
    }
    let hir = &analysis.hir;
    if let Some((id, _)) = hir.functions.iter().find(|(_, f)| f.name.as_str() == name) {
        return BodyOwner::Fn(id);
    }
    if let Some((id, _)) = hir
        .consts
        .iter()
        .find(|(_, c)| c.name.as_ref().is_some_and(|n| n.as_str() == name))
    {
        return BodyOwner::Const(id);
    }
    let (id, _) = hir
        .statics
        .iter()
        .find(|(_, s)| s.name.as_str() == name)
        .expect("the item exists");
    BodyOwner::Static(id)
}

/// The MIR of the item named `name` in `text` after promotion, then the
/// bodies of the constants promoted out of it, each validated and printed.
pub fn promoted_mir_of(text: &str, name: &str) -> String {
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let owner = body_owner(&cx, &analysis, name);
    let mut ev = bluing_mir::interpret::Evaluator::new(&mut cx, &mut queries);
    let promoted = ev.mir_promoted(owner).expect("the item has MIR");
    assert!(ev.q.diagnostics.is_empty(), "{:?}", ev.q.diagnostics);
    drop(ev);
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let bodies = std::iter::once(&promoted.body).chain(&promoted.promoted);
    let printed: Vec<String> = bodies
        .map(|body| {
            let printed = bluing_mir::mir::print_body(body, &mut cx, Some(env.generics()));
            let problems = bluing_mir::mir::validate(body, &mut cx, &mut queries, &mut env);
            assert!(problems.is_empty(), "{problems:#?}\n{printed}");
            printed
        })
        .collect();
    printed.join("\n")
}

/// The runtime MIR of the item named `name` in `text` (after promotion
/// and the passes after borrow checking), validated and printed.
pub fn runtime_mir_of(text: &str, name: &str) -> String {
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let owner = body_owner(&cx, &analysis, name);
    let mut ev = bluing_mir::interpret::Evaluator::new(&mut cx, &mut queries);
    let promoted = ev.mir_promoted(owner).expect("the item has MIR");
    assert!(ev.q.diagnostics.is_empty(), "{:?}", ev.q.diagnostics);
    drop(ev);
    let mut env = bluing_typeck::BodyEnv::new(&mut cx, owner);
    let mut body = (*promoted.body).clone();
    bluing_mir::transform::runtime_mir(&mut cx, &mut queries, &mut env, &mut body);
    let printed = bluing_mir::mir::print_body(&body, &mut cx, Some(env.generics()));
    let problems = bluing_mir::mir::validate(&body, &mut cx, &mut queries, &mut env);
    assert!(problems.is_empty(), "{problems:#?}\n{printed}");
    printed
}

/// The values of the statics of `text`, evaluated, as
/// `tests/statics/rustc-statics.py` prints rustc's: each static's size,
/// alignment and bytes (`__` uninitialized), pointers by what they point
/// to, and the memory of the static's own after it.
pub fn statics_of(text: &str) -> String {
    use bluing_mir::interpret::{Evaluator, GlobalAlloc};
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let mut ev = Evaluator::new(&mut cx, &mut queries);
    ev.evaluate_crates(&[script]);
    assert!(ev.q.diagnostics.is_empty(), "{:?}", ev.q.diagnostics);
    let mut statics: Vec<_> = analysis.hir.statics.iter().collect();
    statics.sort_by_key(|(_, s)| s.loc.range.start());
    let mut out = String::new();
    for (id, s) in statics {
        out.push_str(&format!("== {}\n", s.name));
        let root = ev.q.eval.globals.static_alloc(id);
        let mut own = Vec::new();
        out.push_str(&render(&ev.q.eval.globals, root, &mut own, &analysis));
        let mut index = 0;
        while index < own.len() {
            let line = render(&ev.q.eval.globals, own[index], &mut own, &analysis);
            out.push_str(&format!("alloc{index} {line}"));
            index += 1;
        }
    }
    return out;

    fn render(
        globals: &bluing_mir::interpret::Globals,
        alloc: bluing_mir::interpret::AllocId,
        own: &mut Vec<bluing_mir::interpret::AllocId>,
        analysis: &Analysis,
    ) -> String {
        let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(&alloc) else {
            panic!("{alloc} is evaluated memory");
        };
        let mut tokens = Vec::new();
        let mut at = 0;
        while at < memory.bytes.len() {
            if let Some(provenance) = memory.provenance.get(&(at as u64)) {
                let target = provenance.alloc;
                let offset = memory.bytes[at..at + 4]
                    .iter()
                    .rev()
                    .fold(0u64, |acc, &b| acc << 8 | u64::from(b));
                let mut label = match (globals.static_of(target), globals.allocs.get(&target)) {
                    (Some(id), _) => format!("static {}", analysis.hir.statics[id].name),
                    (None, Some(GlobalAlloc::Function { callable, .. })) => match callable {
                        bluing_ty::ty::CallableId::Fn(id) => {
                            format!("fn {}", analysis.hir.functions[*id].name)
                        }
                        other => format!("fn {other:?}"),
                    },
                    _ => {
                        if !own.contains(&target) {
                            own.push(target);
                        }
                        let index = own.iter().position(|&a| a == target).expect("added");
                        format!("alloc{index}")
                    }
                };
                if offset != 0 {
                    label.push_str(&format!("+{offset:#x}"));
                }
                if provenance.immutable {
                    label.push_str(" imm");
                }
                tokens.push(format!("<{label}>"));
                at += 4;
            } else if memory.init[at] {
                tokens.push(format!("{:02x}", memory.bytes[at]));
                at += 1;
            } else {
                tokens.push("__".to_owned());
                at += 1;
            }
        }
        format!(
            "size {}, align {}: {}\n",
            memory.bytes.len(),
            memory.align,
            tokens.join(" ")
        )
    }
}

/// The script's items the collector finds, as rustc's
/// `-Zprint-mono-items` prints them (`fn PATH`, `static PATH`), sorted;
/// the standard library's are left out, which rustc links instead.
pub fn mono_items_of(text: &str) -> String {
    use bluing_mir::interpret::Evaluator;
    use bluing_mir::mono::Reachability;
    use bluing_mir::mono::collector::{MonoItem, collect};
    use bluing_mir::mono::instance::InstanceDef;
    let (mut analysis, graph, script) = analyze(text);
    let lints = std::mem::take(&mut analysis.lint_levels);
    let mut cx = bluing_ty::collect(&analysis, &graph);
    let mut queries = check(&mut cx, lints, &analysis, script);
    let mut ev = Evaluator::new(&mut cx, &mut queries);
    ev.promote_all();
    ev.evaluate_crates(&[script]);
    let reachability = Reachability::compute(&mut ev, script);
    ev.q.build_other_crates();
    let mono = collect(&mut ev, &[(script, &reachability)]);
    assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
    assert!(ev.q.diagnostics.is_empty(), "{:?}", ev.q.diagnostics);
    let hir = &analysis.hir;
    let in_script = |module: bluing_hir::ModuleId| hir.modules[module].krate == script;
    let mut lines: Vec<String> = Vec::new();
    for item in mono.items {
        let local = match item {
            MonoItem::Static(id) => in_script(hir.statics[id].module),
            MonoItem::Fn(instance) => match instance.def {
                InstanceDef::Item(bluing_ty::ty::CallableId::Fn(id)) => {
                    let def = bluing_hir::effective_vis::VisDef::Def(bluing_hir::DefId::Fn(id));
                    in_script(def.parent_module(hir))
                }
                InstanceDef::Item(bluing_ty::ty::CallableId::StructCtor(id)) => {
                    in_script(hir.structs[id].module)
                }
                InstanceDef::Item(bluing_ty::ty::CallableId::VariantCtor(id)) => {
                    in_script(hir.enums[hir.variants[id].parent].module)
                }
                InstanceDef::CloneShim(..) | InstanceDef::Intrinsic(_) => false,
            },
        };
        if local {
            lines.push(format!(
                "MONO_ITEM {}",
                bluing_mir::mono::print::mono_item(ev.cx, item)
            ));
        }
    }
    lines.sort();
    lines.join("\n")
}
