//! Checks what Bluing knows of rustc's lints against `rustc -W help`: the
//! lints Bluing implements (their default levels and groups) and the names
//! of the groups. rustc must be on `PATH`, as for the oracle.

use std::collections::BTreeMap;
use std::process::Command;

use bluing_base::lint::{GROUPS, Level, Lint};

/// Lints whose default level the 2024 edition raises, which `-W help` does
/// not show.
const EDITION_2024_LEVELS: &[(Lint, Level)] = &[(Lint::StaticMutRefs, Level::Deny)];

#[test]
fn lints_are_rustcs() {
    let output = Command::new("rustc")
        .args(["-W", "help"])
        .output()
        .expect("run rustc");
    let help = String::from_utf8(output.stdout).expect("UTF-8 help");
    let (lints, groups) = parse(&help);
    for lint in Lint::ALL {
        let name = lint.name();
        let level = EDITION_2024_LEVELS
            .iter()
            .find(|(edition_lint, _)| *edition_lint == lint)
            .map_or_else(
                || lints.get(name).cloned().unwrap_or_default(),
                |(_, level)| level.as_str().to_owned(),
            );
        assert_eq!(level, lint.default_level().as_str(), "level of `{name}`");
        let mut in_groups: Vec<&str> = groups
            .iter()
            .filter(|(_, members)| members.iter().any(|member| member == name))
            .map(|(group, _)| group.as_str())
            .collect();
        in_groups.sort_unstable();
        let mut expected = lint.groups().to_vec();
        expected.sort_unstable();
        assert_eq!(in_groups, expected, "groups of `{name}`");
    }
    let mut names: Vec<&str> = groups
        .keys()
        .map(String::as_str)
        .filter(|group| *group != "warnings")
        .collect();
    names.sort_unstable();
    let mut known = GROUPS.to_vec();
    known.sort_unstable();
    assert_eq!(names, known, "rustc's lint groups");
}

/// Each lint's default level, and each group's members, from `-W help`
/// (whose names use `-` for `_`).
fn parse(help: &str) -> (BTreeMap<String, String>, BTreeMap<String, Vec<String>>) {
    let snake = |name: &str| name.replace('-', "_");
    let mut lints = BTreeMap::new();
    let mut groups = BTreeMap::new();
    let mut in_groups = false;
    for line in help.lines() {
        if line.starts_with("Lint groups provided by rustc") {
            in_groups = true;
            continue;
        }
        if line.starts_with("Lint tools like Clippy") {
            break;
        }
        let words: Vec<&str> = line.split_whitespace().collect();
        if in_groups {
            if let [name, members @ ..] = words.as_slice()
                && *name != "name"
                && *name != "----"
            {
                let members = members
                    .join(" ")
                    .split(',')
                    .map(|member| snake(member.trim()))
                    .collect();
                groups.insert(snake(name), members);
            }
        } else if let [name, level, ..] = words.as_slice()
            && matches!(*level, "allow" | "warn" | "deny" | "forbid")
        {
            lints.insert(snake(name), (*level).to_owned());
        }
    }
    (lints, groups)
}
