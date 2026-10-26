#!/usr/bin/env python3
"""Prints rustc's built MIR of an item, in the form Bluing's MIR printer
gives, for the expected `.mir` files of `tests/mir.rs`.

    rustc-mir.py PROGRAM.blu ITEM > PROGRAM.ITEM.mir

It compiles the program (a Bluing script is a Rust library) with a nightly
rustc of the version Bluing follows, `-Zdump-mir=built`, for wasm32, and
normalizes what Bluing does not print the same way: source scopes (every
`debug` and `let` line at the top, by local), user type annotations (built
in milestone 5), the names of statics' allocations, and type paths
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

program, item = sys.argv[1], sys.argv[2]
rustc = os.environ.get('RUSTC', 'rustc')
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
shutil.copy(program, source)
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=metadata',
     '--target', 'wasm32-unknown-unknown', '-Zdump-mir=built',
     '-Zdump-mir-dir=' + out, '-o', os.path.join(out, 'out'), source],
    capture_output=True, text=True)
if result.returncode != 0:
    sys.exit(result.stderr)
dumps = [f for f in glob.glob(os.path.join(out, '*.built.after.mir'))
         if re.search(r'\.' + re.escape(item) + r'\.[^.]*\.built', os.path.basename(f))]
if not dumps:
    sys.exit('no MIR for ' + item)
text = open(dumps[0]).read()
allocs = dict(re.findall(r'^(alloc\d+) \(static: (\w+),', text, re.M))
text = re.sub(r'const \{(alloc\d+): [^}]*\}',
              lambda m: 'const {static %s}' % allocs.get(m.group(1), m.group(1)), text)
head, debugs, lets, blocks = None, [], [], []
in_blocks = False
for line in text.splitlines():
    s = line.strip()
    if 'AscribeUserType(' in s or s.startswith('|') or s.startswith('//'):
        continue
    if re.match(r'alloc\d+ ', s):
        break
    if not s:
        if in_blocks:
            blocks.append('')
        continue
    if head is None:
        head = line
        continue
    if re.match(r'bb\d+', s):
        in_blocks = True
    if not in_blocks:
        if s.startswith('debug '):
            debugs.append(s)
        elif s.startswith('let '):
            lets.append(re.sub(r' as UserTypeProjection.*;$', ';', s))
        continue
    blocks.append(line)
local = lambda line, pattern: int(re.search(pattern, line).group(1))
debugs.sort(key=lambda line: local(line, r'=> _(\d+);'))
lets.sort(key=lambda line: local(line, r'_(\d+):'))
mir = '\n'.join([head] + ['    ' + l for l in debugs + lets] + [''] + blocks)
mir = re.sub(r'std::option::Option', 'Option', mir)
mir = re.sub(r'std::result::Result', 'Result', mir)
mir = mir.replace("::<'_>", '').replace("<'_>", '').replace("'_, ", '')
mir = re.sub(r'\n\n+', '\n\n', mir)
print(mir.rstrip('\n'))
