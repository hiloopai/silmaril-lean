#!/usr/bin/env python3
"""Select source spans and emit scratch Lean slice certificates and bench config.

The generated Lean module is deliberately written outside the repository.  It
contains no copied SQLite bytes.  `include_bytes` reads the pinned source at
check time and `kbytes_def` supplies the kernel's chunked representation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


SECTOR = 4096
LEAF = 32768
FANOUT = 4
SOURCE = Path("corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c")
SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"


def pack(data: bytes) -> int:
    return int.from_bytes(data, "little")


def blocks(lo: int, hi: int, width: int) -> list[list[int]]:
    if lo == hi:
        return []
    out = []
    first = lo // width
    last = (hi - 1) // width
    for block in range(first, last + 1):
        a, b = max(lo, block * width), min(hi, (block + 1) * width)
        out.append([a, b])
    return out


def choose(rows: list[dict], cap: int, byte_cap: int) -> list[dict]:
    functions = [r for r in rows if r["class"] == "function_definition"]
    functions.sort(key=lambda r: (r["lo"], r["hi"]))
    long = max(functions, key=lambda r: r["length"], default=None)
    selected = []
    used = 0
    if long is not None:
        selected.append(long)
        # The long row is staged through chunk certificates. Its whole-span
        # theorem is outside the byte cap and is not counted against the
        # ordinary full-slice batch budget.
        used = 0
    for row in functions:
        if row in selected or len(selected) >= cap or used + row["length"] > byte_cap:
            continue
        selected.append(row)
        used += row["length"]
    return selected


def lean_identifier(name: str, index: int) -> str:
    safe = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in name)
    return f"slice_{index:04d}_{safe}"


def emit(manifest: dict, out: Path, cap: int, byte_cap: int, source_override: Path | None = None) -> dict:
    source = (source_override or Path(manifest["source"]["path"])).resolve()
    if manifest["source"]["sha256"] != SHA256 or source.read_bytes().__len__() != manifest["source"]["bytes"]:
        raise ValueError("manifest source pin does not match the requested SQLite source")
    selected = choose(manifest["rows"], cap, byte_cap)
    if not selected:
        raise ValueError("caps selected no function definitions")
    rows = []
    for index, row in enumerate(selected):
        raw = source.read_bytes()[row["lo"]:row["hi"]]
        expected = pack(raw)
        rows.append({**row, "id": lean_identifier(row["name"], index),
                     "expected": hex(expected) if row["length"] <= 4096 else None,
                     "sha256": hashlib.sha256(raw).hexdigest(),
                     "sectors": blocks(row["lo"], row["hi"], SECTOR),
                     "leaves": blocks(row["lo"], row["hi"], LEAF),
                     "chunks": blocks(row["lo"], row["hi"], SECTOR)})
    out.mkdir(parents=True, exist_ok=True)
    module = out / "SqliteCFunctions.lean"
    proof_module = out / "SqliteCFunctionsProof.lean"
    source_literal = source.as_posix()
    lines = [
        "module", "", "public import Silmaril.Data.IncludeBytes",
        "public import Silmaril.Data.IncludeBytes.Kernel",
        "",
        "set_option maxRecDepth 1000000", "", "@[expose] public section",
        "namespace SqliteCFunctions", "",
        "open Silmaril.KBytes",
        f"noncomputable def raw : ByteArray := include_bytes \"{source_literal}\"", "",
        "kbytes_def file of_include raw", "",
        "noncomputable def read (offset width : Nat) : Option Nat := file.readLE offset width", "",
    ]
    base_lines = lines + ["", "end SqliteCFunctions", ""]
    module.write_text("\n".join(base_lines))
    proof_lines = ["module", "", "public import SqliteCFunctions", "", "namespace SqliteCFunctions", ""]
    for row in rows:
        if row["expected"] is not None:
            proof_lines.append(f"theorem {row['id']}_slice : read {row['lo']} {row['length']} = some {row['expected']} := by decide +kernel")
        for chunk_index, (lo, hi) in enumerate(row["chunks"]):
            value = pack(source.read_bytes()[lo:hi])
            proof_lines.append(f"theorem {row['id']}_chunk_{chunk_index:03d} : read {lo} {hi - lo} = some {value:#x} := by decide +kernel")
    proof_lines += ["", "end SqliteCFunctions", ""]
    proof_module.write_text("\n".join(proof_lines))
    receipt = {"schema": "silmaril.hdd.sqlite-c-functions.proofs.v1", "source": manifest["source"],
               "layout": {"sector_bytes": SECTOR, "leaf_bytes": LEAF, "fanout": FANOUT},
               "caps": {"functions": cap, "bytes": byte_cap}, "rows": rows,
               "module": str(module), "proof_module": str(proof_module),
               "module_bytes": module.stat().st_size, "proof_module_bytes": proof_module.stat().st_size,
               "payload_policy": "source is read by include_bytes at check time and is not emitted"}
    (out / "proof-manifest.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    return receipt


def bench_config(receipt: dict, out: Path) -> None:
    module = Path(receipt["proof_module"])
    profile = {"default": {"imports": ["SqliteCFunctionsProof"], "reader": "SqliteCFunctions.read",
                            "sources": [str(module)], "oleans": [str(module.with_suffix(".olean"))]}}
    variants = []
    for sector in (512, 1024, 4096):
        variants.append({"sector_bytes": sector, "leaf_bytes": LEAF, "fanout": FANOUT,
                         "topology": {"layout": "coordinate with c64475bc", "sector_bytes": sector},
                         "profiles": {"sqlite-functions": profile}})
    config = {"schema": "silmaril.hdd.sqlite-c-functions.bench.v1", "input_sha256": SHA256,
              "variants": variants}
    out.write_text(json.dumps(config, indent=2, sort_keys=True) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("manifest", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--max-functions", type=int, default=8)
    parser.add_argument("--max-bytes", type=int, default=131072)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--bench-config", type=Path)
    args = parser.parse_args()
    receipt = emit(json.loads(args.manifest.read_text()), args.out, args.max_functions, args.max_bytes, args.source)
    if args.bench_config:
        bench_config(receipt, args.bench_config)
    print(json.dumps({"selected": len(receipt["rows"]), "bytes": sum(r["length"] for r in receipt["rows"]),
                      "module": receipt["module"]}, sort_keys=True))


if __name__ == "__main__":
    main()
