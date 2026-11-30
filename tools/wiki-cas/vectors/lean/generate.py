#!/usr/bin/env python3
"""Regenerate ../data/hydrogen.json and ../data/depth.json from Silmaril's own encoders, and
../data/negative.json.

usage: generate.py SILMARIL_REPO BUILD_DIR           materialize, build, emit, assemble and derive
       generate.py --depth SILMARIL_REPO BUILD_DIR   only depth.json (builds what it imports)
       generate.py --derive                          only re-derive negative.json from hydrogen.json

For historical sources supplied by the caller, set WIKI_VECTOR_SOURCE_REV to their revision.
BUILD_DIR receives this Lake project and verbatim copies of the pinned Silmaril modules that the
probes and the emitter import (`git cat-file` at REV; each copy's blob is checked). Mathlib and
the other packages are fetched by Lake at the revisions in lake-manifest.json, which equal
Silmaril's. The build runs with LEAN_NUM_THREADS=4 under nice.
"""
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys

REV = os.environ.get('WIKI_VECTOR_SOURCE_REV')
HYDROGEN = 'Silmaril.Prototypes.Covalence.Hydrogen.'
TARGETS = [HYDROGEN + m for m in ('SelfEditTest', 'SelfEdit.ConservativeTest', 'ObjectCodecTest',
                                  'LexiconsTest', 'JsonTest', 'Ground.CodecTest')]
TARGETS += ['Silmaril.Wasm.Accel.FastHash', 'Silmaril.Formats.Atproto.CidText']
PROJECT = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SuccessorProbe.lean',
           'SuccessorScan.lean', 'HydrogenVectors.lean', 'DepthVectors.lean']
# What DepthVectors.lean imports.
DEPTH_TARGETS = [HYDROGEN + 'ObjectCodecTest', 'Silmaril.Wasm.Accel.FastHash',
                 'Silmaril.Formats.Atproto.CidText']
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$')


def git(repo, *args):
    return subprocess.run(['git', '-C', repo, *args], capture_output=True, check=True).stdout


def imports(source):
    """Imports in a module header: everything before the first non-import command."""
    found = []
    for line in re.sub(r'/-.*?-/', '', source, flags=re.S).splitlines():
        line = line.split('--')[0].strip()
        if line in ('', 'module', 'prelude'):
            continue
        match = IMPORT.match(line)
        if not match:
            break
        found.append(match.group(1))
    return found


def materialize(repo, out):
    """Copy the Silmaril import closure of TARGETS at REV into out; return [{path, blob}]."""
    if not REV:
        sys.exit('set WIKI_VECTOR_SOURCE_REV to the archived input revision')
    files, stack, seen = [], list(TARGETS), set()
    while stack:
        module = stack.pop()
        if module in seen or not module.startswith('Silmaril.'):
            continue
        seen.add(module)
        path = module.replace('.', '/') + '.lean'
        blob = git(repo, 'rev-parse', f'{REV}:{path}').decode().strip()
        data = git(repo, 'cat-file', 'blob', blob)
        dest = os.path.join(out, path)
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'wb') as f:
            f.write(data)
        copied = subprocess.run(['git', 'hash-object', dest], capture_output=True, text=True,
                                check=True).stdout.strip()
        if copied != blob:
            sys.exit(f'{path}: copy {copied} != pinned blob {blob}')
        files.append({'path': path, 'blob': blob})
        stack.extend(imports(data.decode('utf-8')))
    return sorted(files, key=lambda f: f['path'])


def lake(build, *args, env=None):
    cmd = ['nice', '-n', '10', 'lake', *args]
    print('+', ' '.join(cmd), flush=True)
    subprocess.run(cmd, cwd=build, check=True, env={**os.environ, 'LEAN_NUM_THREADS': '4', **(env or {})})


def prepare(repo, build):
    os.makedirs(build, exist_ok=True)
    for name in PROJECT:
        shutil.copy(os.path.join(HERE, name), build)
    return materialize(repo, build)


def toolchain(build):
    return subprocess.run(['lean', '--version'], cwd=build, capture_output=True, text=True,
                          check=True).stdout.strip()


def depth(build, files):
    """depth.json: the bounded profile's 126/127 boundary vectors and out-of-profile records."""
    raw = os.path.join(build, 'depth-vectors.json')
    lake(build, 'env', 'lean', 'DepthVectors.lean', env={'WIKI_DEPTH_OUT': raw})
    emitted = json.load(open(raw))
    listing = json.dumps(files, sort_keys=True).encode()
    write('depth.json', {'provenance': {
        'producer': 'Silmaril Block.encode and BLAKE3, run by tools/wiki-cas/vectors/lean/DepthVectors.lean',
        'closure': {'modules': len(files), 'sha256': hashlib.sha256(listing).hexdigest()},
        'toolchain': toolchain(build),
        'generator': 'python3 tools/wiki-cas/vectors/lean/generate.py --depth SILMARIL_REPO BUILD_DIR',
        'profile': "P10's bounded DASL profile: at most maxDepth nested lists and maps (a scalar has "
                   'depth 0, [] has depth 1), as covalence-lib-dasl MAX_DEPTH. Deeper blocks are out '
                   'of profile: readers must reject them with TooDeep. Hydrogen itself has no bound.',
        'expect': 'ok if depth <= maxDepth, else TooDeep',
        'outOfProfile': 'hydrogen.json records deeper than maxDepth, by name and CID; required negatives'},
        **emitted})


def generate(repo, build):
    files = prepare(repo, build)
    lake(build, 'build', 'Silmaril', 'SuccessorProbe')
    depth(build, files)
    raw = os.path.join(build, 'hydrogen-vectors.json')
    lake(build, 'env', 'lean', 'HydrogenVectors.lean', env={'WIKI_VECTORS_OUT': raw})
    vectors = json.load(open(raw))
    sources = sorted({v['source']['file'] for v in vectors})
    blobs = {f['path']: f['blob'] for f in files}
    listing = json.dumps(files, sort_keys=True).encode()
    manifest = json.load(open(os.path.join(build, 'lake-manifest.json')))
    doc = {'provenance': {
        'producer': "Silmaril Hydrogen encoders, run by tools/wiki-cas/vectors/lean/HydrogenVectors.lean",
        'sampleSources': [{'path': path, 'blob': blobs[path]} for path in sources],
        'closure': {'modules': len(files), 'sha256': hashlib.sha256(listing).hexdigest(),
                    'note': 'sha256 of the sorted JSON [{path, blob}] of every copied Silmaril module'},
        'dependencies': {p['name']: p['rev'] for p in manifest['packages']},
        'toolchain': toolchain(build),
        'generator': 'python3 tools/wiki-cas/vectors/lean/generate.py SILMARIL_REPO BUILD_DIR',
        'cid': 'BLAKE3/DRISL CIDv1 of `bytes` by Silmaril.Wasm.Accel.Fast.blake3, text by Cid.toText',
        'lexiconValid': 'Silmaril.Formats.Lexicon.validate Lexicons.catalogue ref tree',
        'silmarilReads': "the ref's Silmaril schema reader accepts the tree",
        'count': len(vectors)},
        'vectors': vectors}
    write('hydrogen.json', doc)
    derive()


def write(name, doc):
    with open(os.path.join(DATA, name), 'w') as f:
        json.dump(doc, f, indent=1, ensure_ascii=False)
        f.write('\n')


def head(buf, at):
    """(major type, argument, offset after the head) of the CBOR item at `at`."""
    major, info = buf[at] >> 5, buf[at] & 31
    if info < 24:
        return major, info, at + 1
    size = {24: 1, 25: 2, 26: 4, 27: 8}[info]
    return major, int.from_bytes(buf[at + 1:at + 1 + size], 'big'), at + 1 + size


def walk(buf, at, found):
    """End of the item at `at`; records integer items, map entries and tag-42 links."""
    major, argument, end = head(buf, at)
    if major in (0, 1):
        found['integers'].append((at, end))
    elif major in (2, 3):
        end += argument
    elif major == 4:
        for _ in range(argument):
            end = walk(buf, end, found)
    elif major == 5:
        entries = []
        for _ in range(argument):
            key = end
            value = walk(buf, key, found)
            end = walk(buf, value, found)
            entries.append((key, end))
        found['maps'].append((at, entries))
    elif major == 6:
        found['links'].append(end)
        end = walk(buf, end, found)
    return end


def derive():
    """Mechanical negatives from two Hydrogen vectors; `expect` is covalence-lib-dasl's error."""
    doc = json.load(open(os.path.join(DATA, 'hydrogen.json')))
    by_name = {v['name']: v for v in doc['vectors']}
    out = []

    def add(name, base, operation, mutated, expect):
        out.append({'name': name, 'from': base['name'], 'operation': operation,
                    'bytes': bytes(mutated).hex(), 'cid': base['cid'], 'expect': expect})

    for base_name in ('LexiconsTest.judgment', 'ObjectCodecTest.kernelFact'):
        base = by_name[base_name]
        buf = bytes.fromhex(base['bytes'])
        found = {'integers': [], 'maps': [], 'links': []}
        assert walk(buf, 0, found) == len(buf)
        top, entries = found['maps'][-1]
        assert top == 0 and buf[0] >> 5 == 5 and 2 <= len(entries) < 23
        first, second = entries[0], entries[1]
        if base_name == 'LexiconsTest.judgment':
            swapped = buf[:first[0]] + buf[second[0]:second[1]] + buf[first[0]:first[1]] + buf[second[1]:]
            add('key-order', base, 'swap the first two entries of the top-level map', swapped,
                'Malformed: map keys are not in DRISL order')
            entry = buf[first[0]:first[1]]
            duplicate = bytes([buf[0] + 1]) + buf[1:first[1]] + entry + buf[first[1]:]
            add('duplicate-key', base, 'repeat the first top-level entry and count it', duplicate,
                'Malformed: map keys are not in DRISL order')
            start, end = found['integers'][0]
            value = buf[start] & 31
            assert buf[start] >> 5 == 0 and end == start + 1
            add('float', base, f'replace the first integer ({value}) by the float64 {value}.0',
                buf[:start] + b'\xfb' + struct.pack('>d', value) + buf[end:], 'Float')
            add('integer-outside-i64', base, 'replace the first integer by 2^64-1',
                buf[:start] + b'\x1b' + b'\xff' * 8 + buf[end:], 'Malformed: integer is outside i64')
            add('non-minimal-head', base, f'write the first integer ({value}) with a 1-byte argument',
                buf[:start] + bytes([0x18, value]) + buf[end:], 'Malformed: head is not minimal')
        else:
            link = found['links'][0]
            assert buf[link:link + 3] == b'\x58\x25\x00'
            digest_end = link + 3 + 36
            flipped = bytearray(buf)
            flipped[digest_end - 1] ^= 0x01
            add('flipped-byte', base, 'flip the low bit of the last digest byte of the first link',
                flipped, 'CidMismatch')
            add('link-without-zero', base, 'drop the zero byte of the first tag-42 payload',
                buf[:link] + b'\x58\x24' + buf[link + 3:], 'Malformed: a CID must start with a zero byte')
            add('link-cid-version', base, 'set the CID version of the first link to 2',
                buf[:link + 3] + b'\x02' + buf[link + 4:], 'Cid: not exactly one binary CIDv1')
            add('link-not-bytes', base, 'make the first tag-42 payload a text string',
                buf[:link] + b'\x78' + buf[link + 1:], 'Malformed: a CID must be a byte string')
    write('negative.json', {'provenance': {
        'derivedFrom': 'data/hydrogen.json', 'count': len(out),
        'generator': 'python3 tools/wiki-cas/vectors/lean/generate.py --derive',
        'cid': "the base vector's CID; `expect` is the covalence-lib-dasl rejection"},
        'vectors': out})


if __name__ == '__main__':
    if sys.argv[1:] == ['--derive']:
        derive()
    elif len(sys.argv) == 4 and sys.argv[1] == '--depth':
        built = prepare(*sys.argv[2:])
        lake(sys.argv[3], 'build', *DEPTH_TARGETS)
        depth(sys.argv[3], built)
    elif len(sys.argv) == 3:
        generate(*sys.argv[1:])
    else:
        sys.exit(__doc__)
