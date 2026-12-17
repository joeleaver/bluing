#!/usr/bin/env python3
"""Prints rustc's values of the public statics of a program, in the form
`tests/statics.rs` prints Bluing's, for the expected `.statics` files.

    rustc-statics.py PROGRAM.blu > PROGRAM.statics

It compiles the program (a Bluing script is a Rust library) with a nightly
rustc of the version Bluing follows, for wasm32, with a function taking a
raw pointer to each `pub static`, and reads the statics' memory from the
optimized MIR rustc dumps for those functions (`-Zdump-mir`). Each static
prints its size, alignment and bytes (`__` uninitialized); a pointer prints
what it points to (`<static S+0x4 imm>`, `<fn f>`, or `<allocN>` for memory
of the static's own, printed after it in the order first pointed to). Set
RUSTC to the nightly rustc to use.
"""
import os
import re
import subprocess
import sys
import tempfile

program = sys.argv[1]
rustc = os.environ.get('RUSTC', 'rustc')
text = open(program).read()
names = re.findall(r'^pub static (?:mut )?(\w+)', text, re.M)
lines = [text]
for name in names:
    lines.append('pub fn bluing_static_%s() -> *const () { &raw const %s as *const () }'
                 % (name, name))
out = tempfile.mkdtemp()
source = os.path.join(out, 'program.rs')
open(source, 'w').write('\n'.join(lines) + '\n')
dump = os.path.join(out, 'mir')
result = subprocess.run(
    [rustc, '--edition', '2024', '--crate-type', 'lib', '--emit=obj',
     '--target', 'wasm32-unknown-unknown', '-Zdump-mir=bluing_static_',
     '-Zdump-mir-dir=' + dump, '--out-dir', out, source],
    capture_output=True, text=True)
if result.returncode != 0:
    sys.exit(result.stderr)

# Every allocation the dumps print: what it is, its size, alignment and
# bytes, each a hex byte, None (uninitialized) or a pointer's target.
allocs = {}
header = re.compile(r'^alloc(\d+) \((?:(static|fn): ([^,)]+))?(?:, )?(?:size: (\d+), align: (\d+))?\)')
for file in os.listdir(dump):
    if not file.endswith('runtime-optimized.after.mir'):
        continue
    current = None
    for line in open(os.path.join(dump, file)):
        m = header.match(line)
        if m:
            id = int(m.group(1))
            current = {'kind': m.group(2), 'name': m.group(3),
                       'size': m.group(4), 'align': m.group(5), 'bytes': []}
            allocs[id] = current
            if m.group(4) is None:
                current = None
            continue
        if current is None or line.startswith('}'):
            current = None
            continue
        data = line.split('│')
        data = data[1] if re.match(r'\s*0x[0-9a-f]+\s*$', data[0]) else data[0]
        for token in re.findall(r'╾[^╼]*╼|__|[0-9a-f]{2}', data):
            if token.startswith('╾'):
                inner = re.sub(r' \(\d+ ptr bytes\)', '', token.strip('╾╼─'))
                m = re.fullmatch(r'a(?:lloc)?(\d+)(?:\+0x([0-9a-f]+))?(<imm>)?', inner)
                current['bytes'].append((int(m.group(1)), int(m.group(2) or '0', 16),
                                         bool(m.group(3))))
                current['bytes'].extend(['ptr'] * 3)
            else:
                current['bytes'].append(None if token == '__' else token)

def render(id, own):
    alloc = allocs[id]
    tokens = []
    for byte in alloc['bytes']:
        if byte == 'ptr':
            continue
        if isinstance(byte, tuple):
            target, offset, imm = byte
            what = allocs[target]
            # A mutable static's own memory is a nested static.
            if what['kind'] == 'static' and '::{nested' not in what['name']:
                label = 'static ' + what['name']
            elif what['kind'] == 'fn':
                label = 'fn ' + what['name'].split('::')[-1]
            else:
                if target not in own:
                    own.append(target)
                label = 'alloc%d' % own.index(target)
            if offset:
                label += '+%#x' % offset
            if imm:
                label += ' imm'
            tokens.append('<%s>' % label)
        else:
            tokens.append('__' if byte is None else byte)
    return 'size %s, align %s: %s' % (alloc['size'], alloc['align'], ' '.join(tokens))

by_name = {a['name']: id for id, a in allocs.items() if a['kind'] == 'static'}
for name in names:
    print('== ' + name)
    own = []
    print(render(by_name[name], own))
    index = 0
    while index < len(own):
        print('alloc%d %s' % (index, render(own[index], own)))
        index += 1
