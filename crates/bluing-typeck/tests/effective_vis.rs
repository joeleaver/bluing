//! Checks effective visibilities against rustc's: each program in
//! `tests/effective_vis` marks items with `// ev`, and the visibilities of
//! what is declared on those lines at each level must print as
//! `NAME.ev` holds them: rustc's, as `effective_vis/rustc-effective-vis.py`
//! prints them from `#[rustc_effective_visibility]`.

mod support;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use bluing_base::{LineIndex, TextRange};
use bluing_hir::effective_vis::{CtorOf, EffectiveVisibilities, Level, VisDef};
use bluing_hir::hir::Fields;
use bluing_hir::resolve::{FieldOwner, Visibility};
use bluing_hir::{Analysis, CrateId, DefId, ModuleId};
use bluing_ty::TyCx;

#[test]
fn effective_visibilities_are_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/effective_vis");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/effective_vis")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let text = fs::read_to_string(&program).expect("read the program");
        let name = program.file_stem().expect("a name").to_string_lossy();
        let expected_path = dir.join(format!("{name}.ev"));
        let expected = fs::read_to_string(&expected_path).unwrap_or_default();
        let actual = effective_visibilities(&text);
        if actual.trim_end() != expected.trim_end() {
            failures.push(format!(
                "{name}: effective visibilities differ from {}:\n{actual}",
                expected_path.display()
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

/// `LINE: levels` for what each marked line declares, as rustc reports
/// it: the item, impl, import or variant there (with its constructor), or
/// else the fields there; identical reports on a line once.
fn effective_visibilities(text: &str) -> String {
    let marked: BTreeSet<u32> = (text.lines().enumerate())
        .filter(|(_, line)| line.trim_end().ends_with("// ev"))
        .map(|(index, _)| index as u32 + 1)
        .collect();
    let mut out = String::new();
    support::with_cx(text, |cx, analysis, root| {
        let krate = analysis.hir.modules[root].krate;
        let table = bluing_ty::privacy::effective_visibilities(cx, krate);
        let file = analysis.hir.modules[root].file;
        let lines = LineIndex::new(&analysis.files.get(file).text);
        let line_of = |range: TextRange| lines.line_col(range.start()).line;
        let mut items: Vec<(u32, VisDef)> = Vec::new();
        let mut fields: Vec<(u32, VisDef)> = Vec::new();
        for (def, range) in declarations(analysis, krate) {
            items.push((line_of(range), def));
        }
        for (owner, range) in field_declarations(analysis, krate) {
            fields.push((line_of(range), owner));
        }
        let mut reports = BTreeSet::new();
        for &line in &marked {
            let on_line: Vec<VisDef> = (items.iter())
                .filter(|(l, _)| *l == line)
                .map(|&(_, def)| def)
                .collect();
            let defs = if on_line.is_empty() {
                (fields.iter())
                    .filter(|(l, _)| *l == line)
                    .map(|&(_, def)| def)
                    .collect()
            } else {
                on_line
            };
            assert!(!defs.is_empty(), "line {line} declares nothing");
            for def in defs {
                reports.insert((line, report(cx, analysis, &table, def)));
            }
        }
        for (line, report) in reports {
            out.push_str(&format!("{line}: {report}\n"));
        }
    });
    out
}

/// The items, impls, imports and variants of the script, with their
/// constructors, and where each is declared.
fn declarations(analysis: &Analysis, krate: CrateId) -> Vec<(VisDef, TextRange)> {
    let hir = &analysis.hir;
    let script = |module: ModuleId| hir.modules[module].krate == krate;
    let mut out = Vec::new();
    for (id, module) in hir.modules.iter() {
        if let (Some(decl), true) = (module.decl, script(id)) {
            out.push((VisDef::Def(DefId::Module(id)), decl.range));
        }
    }
    for (id, s) in hir.structs.iter().filter(|(_, s)| script(s.module)) {
        out.push((VisDef::Def(DefId::Struct(id)), s.loc.range));
        if let Some(ctor) = VisDef::ctor(hir, CtorOf::Struct(id)) {
            out.push((ctor, s.loc.range));
        }
    }
    for (id, e) in hir.enums.iter().filter(|(_, e)| script(e.module)) {
        out.push((VisDef::Def(DefId::Enum(id)), e.loc.range));
        for &variant in &e.variants {
            let range = hir.variants[variant].loc.range;
            out.push((VisDef::Def(DefId::Variant(variant)), range));
            if let Some(ctor) = VisDef::ctor(hir, CtorOf::Variant(variant)) {
                out.push((ctor, range));
            }
        }
    }
    let mut add = |def: DefId, range| {
        if script(VisDef::Def(def).parent_module(hir)) {
            out.push((VisDef::Def(def), range));
        }
    };
    for (id, f) in hir.functions.iter() {
        add(DefId::Fn(id), f.loc.range);
    }
    for (id, t) in hir.traits.iter() {
        add(DefId::Trait(id), t.loc.range);
    }
    for (id, t) in hir.type_aliases.iter() {
        add(DefId::TypeAlias(id), t.loc.range);
    }
    for (id, c) in hir.consts.iter() {
        add(DefId::Const(id), c.loc.range);
    }
    for (id, s) in hir.statics.iter() {
        add(DefId::Static(id), s.loc.range);
    }
    for (id, imp) in hir.impls.iter().filter(|(_, imp)| script(imp.module)) {
        out.push((VisDef::Impl(id), imp.loc.range));
    }
    for (id, import) in hir
        .imports
        .iter()
        .filter(|(_, import)| script(import.module))
    {
        out.push((VisDef::Import(id), import.range));
    }
    out
}

fn field_declarations(analysis: &Analysis, script: CrateId) -> Vec<(VisDef, TextRange)> {
    let hir = &analysis.hir;
    let mut out = Vec::new();
    let mut add = |owner: FieldOwner, fields: &Fields| {
        if let Fields::Record(fields) | Fields::Tuple(fields) = fields {
            for (index, field) in fields.iter().enumerate() {
                out.push((VisDef::Field(owner, index), field.range));
            }
        }
    };
    for (id, s) in hir.structs.iter() {
        if hir.modules[s.module].krate == script {
            add(FieldOwner::Struct(id), &s.fields);
        }
    }
    for (id, v) in hir.variants.iter() {
        if hir.modules[hir.enums[v.parent].module].krate == script {
            add(FieldOwner::Variant(id), &v.fields);
        }
    }
    out
}

/// The levels of `def`, as rustc's `#[rustc_effective_visibility]` prints
/// them.
fn report(
    cx: &TyCx<'_>,
    analysis: &Analysis,
    table: &EffectiveVisibilities,
    def: VisDef,
) -> String {
    let Some(vis) = table.effective_vis(&def) else {
        return "not in the table".to_owned();
    };
    let levels: Vec<String> = (Level::ALL.iter())
        .map(|&level| {
            let shown = show(cx, analysis, def, vis.at_level(level));
            format!("{level:?}: {shown}")
        })
        .collect();
    levels.join(", ")
}

fn show(cx: &TyCx<'_>, analysis: &Analysis, def: VisDef, vis: Visibility) -> String {
    let hir = &analysis.hir;
    match vis {
        Visibility::Public => "pub".to_owned(),
        Visibility::Restricted(module) if hir.modules[module].parent.is_none() => {
            "pub(crate)".to_owned()
        }
        Visibility::Restricted(module) if module == def.parent_module(cx.hir) => {
            "pub(self)".to_owned()
        }
        Visibility::Restricted(mut module) => {
            let mut names = Vec::new();
            while let Some(parent) = hir.modules[module].parent {
                names.push(hir.modules[module].name.clone().expect("a named module"));
                module = parent;
            }
            let path: String = names.iter().rev().map(|name| format!("::{name}")).collect();
            format!("pub(in crate{path})")
        }
    }
}
