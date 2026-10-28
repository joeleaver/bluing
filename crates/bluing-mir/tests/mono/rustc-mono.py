#!/usr/bin/env python3
"""Prints the items of a program's own that rustc's code generation
compiles, as `tests/mono.rs` prints Bluing's, for the expected `.mono`
files.

    rustc-mono.py PROGRAM.blu > PROGRAM.mono

It compiles the program as a library for wasm32 to an object file with a
nightly rustc of the version Bluing follows (set RUSTC), with
`-Zprint-mono-items=yes`, and keeps the items whose definitions are the
program's: not the standard library's (paths from `std::`, `core::`,
`alloc::`, impls of its types, shims, closures). An item of a blanket
impl in the standard library (`<S as std::array::SpecArrayClone>`) cannot
be told apart from an impl of the program's this way: the programs avoid
them.
"""
import os
import re
import subprocess
import sys
import tempfile

program = sys.argv[1]
rustc = os.environ.get('RUSTC', 'rustc')
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
open(source, 'w').write(open(program).read())
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=obj',
     '--target', 'wasm32-unknown-unknown', '-A', 'warnings', '-Zprint-mono-items=yes',
     '-o', os.path.join(out, 'out.o'), source],
    capture_output=True, text=True)
if result.returncode != 0:
    sys.exit('rustc failed:\n' + result.stderr)
items = []
for line in result.stdout.splitlines():
    if not line.startswith('MONO_ITEM '):
        continue
    item = re.sub(r' @@ .*', '', line)
    name = item.split(' ', 2)[2]
    if re.match(r'<?(std|core|alloc)::', name) or ' - shim(' in name or '{closure' in name:
        continue
    items.append(item)
print('\n'.join(sorted(items)))
