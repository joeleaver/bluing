#!/usr/bin/env python3
"""Prints rustc's pass modes for the arguments and result of each `pub fn`
of a program, in the form `tests/abi.rs` prints Bluing's, for the expected
`.abi` files.

    rustc-abi.py PROGRAM.blu > PROGRAM.abi

It compiles the program as a library for wasm32 with a nightly rustc of
the version Bluing follows (set RUSTC), with `#[rustc_abi(debug)]` on each
`pub fn` (which must start a line, without generics), and reads each
`ArgAbi`'s mode: `Direct` (with `zext` for a zero-extended `bool`),
`Pair`, `Cast` (with the integer's size), `Indirect` or `Ignore`.
"""
import os
import re
import subprocess
import sys
import tempfile

program = sys.argv[1]
rustc = os.environ.get('RUSTC', 'rustc')
lines = ['#![feature(rustc_attrs)]', '#![allow(internal_features)]']
names = {}
for line in open(program).read().splitlines():
    m = re.match(r'pub fn (\w+)', line)
    if m:
        lines.append('#[rustc_abi(debug)]')
        names[len(lines) + 1] = m.group(1)
    lines.append(line)
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
open(source, 'w').write('\n'.join(lines) + '\n')
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=metadata',
     '--target', 'wasm32-unknown-unknown', '-A', 'warnings', '-o', os.path.join(out, 'out'), source],
    capture_output=True, text=True)
blocks = re.findall(r'^error: fn_abi_of\(\w+\) = (FnAbi \{.*?^       \})\n\s*--> [^:]+:(\d+):',
                    result.stderr, re.M | re.S)
if len(blocks) != len(names):
    sys.exit('rustc reported %d of %d functions:\n%s' % (len(blocks), len(names), result.stderr[:2000]))


def modes(block):
    """Each ArgAbi's mode, in order (the arguments, then the result)."""
    found = []
    lines = block.splitlines()
    for i, line in enumerate(lines):
        m = re.match(r'\s*mode: (\w+)', line)
        if not m:
            continue
        mode = m.group(1)
        rest = lines[i + 1:]
        end = next((j for j, l in enumerate(rest) if re.match(r'\s*mode: ', l)), len(rest))
        body = '\n'.join(rest[:end])
        if mode == 'Direct' and re.search(r'arg_ext: Zext', body.split('\n),')[0] if '\n),' in body else body):
            mode = 'Direct(zext)'
        elif mode == 'Cast':
            size = re.search(r'unit: Reg \{.*?size: Size\((\d+) bytes\)', body, re.S).group(1)
            mode = 'Cast(%s)' % size
        found.append(mode)
    return found


for block, line in sorted(blocks, key=lambda b: int(b[1])):
    found = modes(block)
    print('== ' + names[int(line)])
    print('ret: ' + found[-1])
    for index, mode in enumerate(found[:-1]):
        print('arg%d: %s' % (index, mode))
