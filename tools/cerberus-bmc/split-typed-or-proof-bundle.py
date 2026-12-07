#!/usr/bin/env python3
"""Extract the exact packet, proof and optional asserted/derived projection bytes."""

from pathlib import Path
import re
import sys

if len(sys.argv) not in (4, 5, 6):
    sys.exit('usage: split-typed-or-proof-bundle.py BUNDLE DAG_OUT PROOF_OUT [ASSERTED_OUT [EDGE_OUT]]')
bundle, *paths = map(Path, sys.argv[1:])
with bundle.open('rb') as f:
    size = re.fullmatch(rb'typed-or-proof-bundle-v([1234]) ([1-9][0-9]{0,6}) ([1-9][0-9]{0,7})'
                        rb'(?: ([1-9][0-9]{0,4}))?(?: ([1-9][0-9]{0,4}))?\n', f.readline(80))
    if size is None:
        sys.exit('invalid bundle header')
    version, *fields = size.groups()
    lengths = [int(n) for n in fields if n is not None]
    limits = [2_000_000, 16_000_000, 16_384, 65_536 if version == b'4' else 4096][:int(version) + 1]
    if len(lengths) != len(limits) or len(paths) != len(limits):
        sys.exit('wrong number of bundle components')
    if any(n > limit for n, limit in zip(lengths, limits)):
        sys.exit('oversized bundle')
    parts = [f.read(n) for n in lengths]
    if [len(part) for part in parts] != lengths or f.read(1):
        sys.exit('invalid bundle framing')
for path, part in zip(paths, parts):
    with path.open('xb') as f:
        f.write(part)
