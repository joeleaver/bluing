#!/usr/bin/env python3
"""Prints rustc's layouts of the public type aliases of a program, in the
form `tests/layout.rs` prints Bluing's, for the expected `.layout` files.

    rustc-layout.py PROGRAM.blu > PROGRAM.layout

It compiles the program (a Bluing script is a Rust library) with a nightly
rustc of the version Bluing follows, for wasm32, with
`#[rustc_dump_layout(debug)]` on each `pub type`, and leaves out the
randomization seed, which only `-Z randomize-layout` uses. Set RUSTC to
the nightly rustc to use.
"""
import os
import re
import subprocess
import sys
import tempfile

program = sys.argv[1]
rustc = os.environ.get('RUSTC', 'rustc')
text = open(program).read()
names = {}
lines = ['#![feature(rustc_attrs)]', '#![allow(internal_features)]']
for line in text.splitlines():
    m = re.match(r'pub type (\w+)', line)
    if m:
        lines.append('#[rustc_dump_layout(debug)]')
        names[len(lines) + 1] = m.group(1)
    lines.append(line)
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
open(source, 'w').write('\n'.join(lines) + '\n')
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=metadata',
     '--target', 'wasm32-unknown-unknown', '-o', os.path.join(out, 'out'), source],
    capture_output=True, text=True)
layouts = {}
blocks = re.findall(r'^error: layout_of\(.*?\) = (Layout \{.*?^       \})\n\s*--> [^:]+:(\d+):',
                    result.stderr, re.M | re.S)
for block, line in blocks:
    block = '\n'.join(l[7:] if l.startswith('       ') else l for l in block.splitlines())
    block = re.sub(r'\n    randomization_seed: \d+,', '', block)
    layouts[int(line)] = block
if len(layouts) != len(names):
    errors = [l for l in result.stderr.splitlines()
              if l.startswith('error') and not l.startswith('error: layout_of')]
    sys.exit('rustc laid out %d of %d aliases: %s' % (len(layouts), len(names), errors[:3]))
for line in sorted(names):
    print('== ' + names[line])
    print(layouts[line])
