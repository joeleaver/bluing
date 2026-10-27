#!/usr/bin/env python3
"""Prints rustc's MIR of an item, in the form Bluing's MIR printer gives,
for the expected `.mir` files of `tests/mir.rs` and `tests/promoted.rs`.

    rustc-mir.py PROGRAM.blu ITEM > PROGRAM.ITEM.mir
    rustc-mir.py --promoted PROGRAM.blu ITEM > PROGRAM.ITEM.mir

It compiles the program (a Bluing script is a Rust library) with a nightly
rustc of the version Bluing follows, for wasm32, dumping MIR: the built MIR
(`-Zdump-mir=built`), or with `--promoted` the MIR after promotion (once
`SimplifyCfg-promote-consts` ran) followed by the bodies of the constants
promoted out of it, as created (before the first pass on them,
`ImpossiblePredicates`; rustc only runs those passes on promoted bodies it
evaluates or generates code for, so a generic item needs a use). It
normalizes what Bluing does not print the same way: user type annotations
(built in milestone 5), the names of statics' allocations, and type paths
(`Option`, not `std::option::Option`; erased lifetime arguments left out).
Set RUSTC to the nightly rustc to use.
"""
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile

args = sys.argv[1:]
promoted = args[0] == '--promoted'
if promoted:
    args = args[1:]
program, item = args
rustc = os.environ.get('RUSTC', 'rustc')
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
shutil.copy(program, source)
dump = 'SimplifyCfg-promote-consts|ImpossiblePredicates' if promoted else 'built'
emit = '--emit=obj' if promoted else '--emit=metadata'
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', emit,
     '--target', 'wasm32-unknown-unknown', '-Zdump-mir=' + dump,
     '-Zdump-mir-dir=' + out, '-o', os.path.join(out, 'out'), source],
    capture_output=True, text=True)
if result.returncode != 0:
    sys.exit(result.stderr)


def dumped(pattern):
    """The dump files whose names match `pattern` after `program.`."""
    return sorted(f for f in glob.glob(os.path.join(out, '*.mir'))
                  if re.fullmatch(r'program\.' + pattern, os.path.basename(f)))


def normalize(text):
    allocs = dict(re.findall(r'^(alloc\d+) \(static: (\w+)[,)]', text, re.M))
    text = re.sub(r'const \{(alloc\d+): [^}]*\}',
                  lambda m: 'const {static %s}' % allocs.get(m.group(1), m.group(1)), text)
    lines = []
    for line in text.splitlines():
        s = line.strip()
        if 'AscribeUserType(' in s or s.startswith('|') or s.startswith('//'):
            continue
        if re.match(r'alloc\d+ ', s):
            break
        lines.append(re.sub(r' as UserTypeProjection.*;$', ';', line))
    mir = '\n'.join(lines).strip('\n')
    mir = re.sub(r'std::option::Option', 'Option', mir)
    mir = re.sub(r'std::result::Result', 'Result', mir)
    mir = mir.replace("::<'_>", '').replace("<'_>", '').replace("'_, ", '')
    return re.sub(r'\n\n+', '\n\n', mir).rstrip('\n')


name = re.escape(item)
if promoted:
    main = dumped(r'(.*-)?' + name + r'\.[^.]*\.SimplifyCfg-promote-consts\.after\.mir')
    if not main:
        sys.exit('no MIR for ' + item)
    bodies = [main[0]]
    index = 0
    while True:
        found = dumped(r'(.*-)?' + name + r'-promoted\[%d\]\.[^.]*\.ImpossiblePredicates\.before\.mir' % index)
        if not found:
            break
        bodies.append(found[0])
        index += 1
    print('\n\n'.join(normalize(open(body).read()) for body in bodies))
else:
    dumps = dumped(r'(.*-)?' + name + r'\.[^.]*\.built\.after\.mir')
    if not dumps:
        sys.exit('no MIR for ' + item)
    print(normalize(open(dumps[0]).read()))
