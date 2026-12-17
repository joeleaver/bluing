#!/usr/bin/env python3
"""Prints rustc's effective visibilities of the items a program marks with
`// ev` at the end of their line, in the form `tests/effective_vis.rs`
prints Bluing's, for the expected `.ev` files.

    rustc-effective-vis.py PROGRAM.blu > PROGRAM.ev

It compiles the program (a Bluing script is a Rust library) with a nightly
rustc of the version Bluing follows, for wasm32, with
`#[rustc_effective_visibility]` on each marked line, which reports the
visibility of the item, field or variant there at each level. Set RUSTC
to the nightly rustc to use.
"""
import os
import re
import subprocess
import sys
import tempfile

program = sys.argv[1]
rustc = os.environ.get('RUSTC', 'rustc')
text = open(program).read()
lines = ['#![feature(rustc_attrs)]', '#![allow(internal_features)]']
# The original line of each line of the compiled file.
origin = {}
for number, line in enumerate(text.splitlines(), 1):
    if line.rstrip().endswith('// ev'):
        indent = line[:len(line) - len(line.lstrip())]
        lines.append(indent + '#[rustc_effective_visibility]')
    lines.append(line)
    origin[len(lines)] = number
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
open(source, 'w').write('\n'.join(lines) + '\n')
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=metadata',
     '--target', 'wasm32-unknown-unknown', '-A', 'warnings',
     '-o', os.path.join(out, 'out'), source],
    capture_output=True, text=True)
reports = re.findall(r'^error: (Direct: .*|not in the table)\n\s*--> [^:]+:(\d+):', result.stderr, re.M)
others = [l for l in result.stderr.splitlines()
          if l.startswith('error') and not l.startswith('error: Direct')
          and not l.startswith('error: not in the table') and not l.startswith('error: aborting')]
if others:
    sys.exit('rustc reported other errors: %s' % others[:3])
printed = sorted((origin[int(line)], report) for report, line in reports)
for line, report in printed:
    print('%d: %s' % (line, report))
