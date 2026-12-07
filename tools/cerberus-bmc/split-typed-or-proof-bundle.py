#!/usr/bin/env python3
"""Extract the exact packet and native proof bytes; this is not authentication."""

from pathlib import Path
import re
import sys

if len(sys.argv) != 4:
    sys.exit('usage: split-typed-or-proof-bundle.py BUNDLE DAG_OUT PROOF_OUT')
bundle, dag, proof = map(Path, sys.argv[1:])
with bundle.open('rb') as f:
    size = re.fullmatch(rb'typed-or-proof-bundle-v1 ([1-9][0-9]{0,6}) ([1-9][0-9]{0,7})\n', f.readline(80))
    if size is None:
        sys.exit('invalid bundle header')
    nd, np = map(int, size.groups())
    if nd > 2_000_000 or np > 16_000_000:
        sys.exit('oversized bundle')
    d, p = f.read(nd), f.read(np)
    if len(d) != nd or len(p) != np or f.read(1):
        sys.exit('invalid bundle framing')
with dag.open('xb') as f:
    f.write(d)
with proof.open('xb') as f:
    f.write(p)
