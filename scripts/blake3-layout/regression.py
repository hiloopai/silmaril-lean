#!/usr/bin/env python3
"""Regression test for `scripts/blake3-layout`: generate stores for edge-case sizes in every page
layout and proof mode, and (with `--kernel`, under `lake env`) compile them with Lean.

Without `--kernel` only generation and the reference digests are checked. With `--kernel` every
generated module is compiled, so each store's root theorem `hash_eq` is checked by the kernel.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]
TOOL = REPO / "scripts/blake3-layout"
sys.path.insert(0, str(TOOL))
sys.path.insert(0, str(REPO / "tools/lean-hdd"))

from reference import Tree, selftest  # noqa: E402
from blake3 import blake3  # noqa: E402  (the HDD verifier's independent implementation)

# Empty, partial chunk, full chunk, partial second chunk, full and partial pages, a partial
# 512-byte half chunk, and uneven left-balanced trees across several modules.
SIZES = (0, 1, 511, 512, 513, 1024, 1025, 3073, 4096, 4097, 8193, 6 * 4096 + 5, 21 * 1024 + 700)
LAYOUTS = (4096, 1024, 512)
MODES = ("staged", "staged-serial", "direct")


def data(size: int) -> bytes:
    rng = random.Random(size)
    return bytes(rng.getrandbits(8) for _ in range(size))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kernel", action="store_true", help="compile the generated stores (run under lake env)")
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    selftest()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for size in SIZES:
            raw = data(size)
            src = root / f"in{size}.bin"
            src.write_bytes(raw)
            expected = blake3(raw).hexdigest()
            assert Tree(raw).digest().hex() == expected, size
            for page in LAYOUTS:
                for mode in MODES:
                    out = root / f"s{size}_{page}_{mode}"
                    build = root / f"b{size}_{page}_{mode}"
                    leaf = max(page, 4096 if page < 4096 else 8192)
                    gen = [sys.executable, "-I", str(TOOL / "blake3_layout.py"), str(src), str(out),
                           "--name", f"T{size}P{page}{mode.replace('-', '')}", "--page-size", str(page),
                           "--leaf-bytes", str(leaf), "--fanout", "2", "--mode", mode,
                           "--batch-bytes", str(2 * page)]
                    if mode == "staged":
                        # The same bytes as an HDD store, and the bridge to its `File`.
                        hdd = root / f"h{size}_{page}"
                        subprocess.run([sys.executable, str(REPO / "tools/lean-hdd/lean_hdd.py"), "generate",
                                        str(src), str(hdd), "--name", f"H{size}P{page}", "--page-size", str(page),
                                        "--leaf-bytes", str(leaf), "--fanout", "2"], check=True)
                        gen += ["--hdd-module", f"Generated.LeanHdd.H{size}P{page}"]
                    subprocess.run(gen, check=True)
                    manifest = json.loads((out / "Store.json").read_text())
                    assert manifest["blake3"] == expected, (size, page, mode)
                    if args.kernel:
                        if mode == "staged":
                            # One output root for both stores (Lean resolves `Generated` in one root).
                            subprocess.run([sys.executable, "-I", str(TOOL / "build_store.py"), str(hdd), str(build),
                                            "--jobs", str(args.jobs)], check=True, capture_output=True)
                        result = subprocess.run([sys.executable, "-I", str(TOOL / "build_store.py"), str(out),
                                                 str(build), "--jobs", str(args.jobs)],
                                                capture_output=True, text=True)
                        if result.returncode:
                            print(result.stdout[-3000:], result.stderr[-3000:], file=sys.stderr)
                            raise SystemExit(f"kernel check failed: {size} bytes, {page}-byte pages, {mode}")
                    print(f"ok {size:6d} bytes {page:5d}-byte pages {mode}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
