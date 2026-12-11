#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd ../codec && sha256sum -c SHA256SUMS)
python3 - <<'PY'
from pathlib import Path
image = bytes.fromhex(Path("../codec/codec.hex").read_text())
if image[59:64] != bytes.fromhex("80 64 24 f6 7f"):
    raise SystemExit("unexpected scratch mask bytes")
PY
topic=Silmaril.Machine.Ghidra.Backends.Codec.Observation
lake build --wfail "+$topic.Checks"
lake env leanchecker --fresh "$topic.Thms"
echo 'Scratch mask observation checks and fresh kernel replay passed.'
