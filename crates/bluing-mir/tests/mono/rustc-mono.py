#!/usr/bin/env python3
"""Prints the items of a program's own that rustc's code generation
compiles, as `tests/mono.rs` prints Bluing's, for the expected `.mono`
files.

    rustc-mono.py PROGRAM.blu > PROGRAM.mono

It compiles the program as a library (or an executable, if its first
line is `// crate-type: bin`) for wasm32 to an object file with a
nightly rustc of the version Bluing follows (set RUSTC), with
`-Zprint-mono-items=yes`, and keeps the items whose definitions are the
program's: not the standard library's (paths from `std::`, `core::`,
`alloc::`, impls of its types, impls of its traits for primitive types,
tuples, arrays, references and pointers, which only it can write by the
orphan rule, shims, closures). An item of a blanket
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
text = open(program).read()
open(source, 'w').write(text)
crate_type = 'bin' if text.startswith('// crate-type: bin\n') else 'lib'
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', crate_type, '--emit=obj',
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
    if re.match(r'<([(\[&*!]|(bool|char|str|[iuf](8|16|32|64|128|size))\b)[^<>]* as (std|core|alloc)::', name):
        continue
    items.append(item)
print('\n'.join(sorted(items)))
