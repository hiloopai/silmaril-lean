#!/usr/bin/env python3
"""Reproduce #7438's ELF function census and static block heuristic as explorer rows.

Runs `scripts/hdd-bench/sqlite-block-stats/measure.py` from #7438's pinned commit (read with
`git show`, never edited) over a locally rebuilt pinned ELF, checks the aggregate metrics the
#7438 document states, and writes `blocks.v1.json` with names, symbol-table provenance, file
offsets, widths and counts only. No ELF bytes, instruction text or assembly leave this process.

    bash tools/hdd-sqlite/build.sh /tmp/sqlite-hdd-elf
    python3 -I tools/sqlite-census-explorer/blocks.py /tmp/sqlite-hdd-elf/libsqlite3.so \
        --out build/sqlite-census-explorer/blocks.v1.json
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
SCHEMA = "silmaril.sqlite-census-explorer.elf-blocks.v1"
PR_BLOCKS = {"pr": 7438, "branch": "codex/hdd-sqlite-block-stats",
             "commit": "8fa6369acb509d688147a97c1dd79db89ad795de"}
MEASURE = "scripts/hdd-bench/sqlite-block-stats/measure.py"
DOC = "docs/projects/hdd-sqlite-block-stats.md"
ELF_SHA256 = "1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"
OBJDUMP = "GNU objdump (GNU Binutils for Debian) 2.44"


def fail(message: str) -> None:
    sys.exit(f"blocks.py: {message}")


def check(name: str, got: object, want: object, checks: list[dict]) -> None:
    if got != want:
        fail(f"{name}: recomputed {got!r}, #7438 states {want!r}")
    checks.append({"check": name, "value": got, "result": "match"})


def load_measure():
    source = subprocess.run(["git", "-C", str(REPO), "show", f"{PR_BLOCKS['commit']}:{MEASURE}"],
                            check=True, capture_output=True).stdout
    tmp = Path(tempfile.mkdtemp()) / "measure_7438.py"
    tmp.write_bytes(source)
    spec = importlib.util.spec_from_file_location("measure_7438", tmp)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("elf", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--objdump", default="objdump")
    args = parser.parse_args()

    blob = args.elf.read_bytes()
    if hashlib.sha256(blob).hexdigest() != ELF_SHA256 or len(blob) != 1_208_128:
        fail("not the pinned ELF")
    version = subprocess.check_output([args.objdump, "--version"], text=True).splitlines()[0]
    if not version.startswith(OBJDUMP):
        fail(f"needs {OBJDUMP}, found {version}")
    measure = load_measure()
    audit = measure.census(blob)
    rows = audit["rows"]
    checks: list[dict] = []
    c, b = audit["counts"], audit["bucket_stats"]
    check("STT_FUNC entries (.dynsym + .symtab)", c["function_entries"], 2028, checks)
    check("positive defined mapped rows", len(rows), 1896, checks)
    check("distinct ranges", c["distinct_ranges"], 1617, checks)
    check("union intervals", c["union_intervals"], 1492, checks)
    check("union bytes", c["union_byte_sum"], 852_589, checks)
    check("alias groups", c["alias_groups"], 279, checks)
    check("alias extra rows", c["alias_extra_symbols"], 279, checks)
    check("rows < 4096 (#7434 subset)", b["lt_4096"]["symbol_rows"], 1873, checks)
    check("row-sum bytes < 4096 (#7434 subset)", b["lt_4096"]["row_sum_bytes"], 640_608, checks)
    check("rows = 4096", b["eq_4096"]["symbol_rows"], 0, checks)
    check("rows > 4096", b["gt_4096"]["symbol_rows"], 23, checks)
    check("rows >= 4096", b["ge_4096"]["symbol_rows"], 23, checks)
    check("row-sum bytes > 4096", b["gt_4096"]["row_sum_bytes"], 274_243, checks)
    check("max function width", b["gt_4096"]["row_size_bytes"]["max"], 42_827, checks)
    check("> 4096 width p50/p90/p99",
          [b["gt_4096"]["row_size_bytes"][k] for k in ("p50", "p90", "p99")], [10_324, 21_538, 42_827], checks)
    big_spans = {(r["file_offset"], r["width"]) for r in rows if r["width"] > 4096}
    check("distinct ranges > 4096", len(big_spans), 22, checks)
    declared = sum(r["width"] for r in rows)
    check("row-sum bytes, all rows", c["positive_mapped_row_byte_sum"], 914_851, checks)
    check("row-sum bytes = #7434 subset + > 4096 rows", declared, 640_608 + 274_243, checks)
    check("distinct-range bytes", c["distinct_range_byte_sum"], 852_589, checks)
    check("distinct ranges >= 4096", audit["distinct_bucket_stats"]["ge_4096"]["distinct_ranges"], 22, checks)
    check("distinct-range length p50/p90/p99/max",
          list(audit["distinct_range_size_bytes"].values()), [176, 1_019, 4_934, 42_827], checks)
    check("distinct-range buckets (< 512, 512-<4096, 4096-<32768, >= 32768)",
          [[v["count"], v["bytes"]] for v in audit["distinct_range_buckets"].values()],
          [[1297, 207_264], [298, 384_881], [21, 217_617], [1, 42_827]], checks)

    instructions, _ = measure.objdump_instructions(args.elf, args.objdump)
    blocks, diagnostics, transfers = measure.decode_stats(rows, instructions)
    check("deduplicated blocks", len(blocks), 52_473, checks)
    check("block bytes", sum(x["bytes"] for x in blocks), 852_589, checks)
    check("valid instruction starts", diagnostics["valid_instruction_starts"], 212_667, checks)
    check("decode gaps or tails", diagnostics.get("decode_gaps_or_tails", 0), 0, checks)
    check("NOP padding bytes", diagnostics["padding_instruction_bytes"], 31_545, checks)
    check("transfers (calls, conditional, unconditional, returns, indirect)",
          [transfers[k] for k in ("calls", "conditional", "unconditional", "returns", "indirect")],
          [12_090, 25_941, 10_198, 2_514, 784], checks)
    check("validated in-function direct targets", transfers["validated_in_function_direct_targets"], 35_353, checks)
    check("unresolved direct targets", transfers["unresolved_direct_targets"], 12_092, checks)
    pct = measure.percentiles
    check("block bytes p50/p90/p99/max", list(pct([x["bytes"] for x in blocks]).values()), [13, 30, 69, 524], checks)
    check("instructions per block p50/p90/p99/max",
          list(pct([x["instructions"] for x in blocks]).values()), [3, 8, 16, 152], checks)

    # Virtual address -> file offset, from the row whose extent holds the block.
    spans = sorted({(r["value"], r["width"], r["file_offset"]) for r in rows})
    per_span: dict[tuple[int, int], Counter] = {}
    for value, width, offset in spans:
        local, _, local_transfers = measure.decode_stats(
            [{"value": value, "width": width}], instructions)
        per_span[(offset, width)] = Counter(
            blocks=len(local), instructions=sum(x["instructions"] for x in local),
            max_block=max((x["bytes"] for x in local), default=0),
            indirect=local_transfers["indirect"])
    starts = sorted((value, offset) for value, _, offset in spans)

    def file_offset(address: int) -> int:
        import bisect
        i = bisect.bisect_right(starts, (address, float("inf"))) - 1
        value, offset = starts[i]
        return offset + address - value

    function_rows = []
    for r in rows:
        stats = per_span[(r["file_offset"], r["width"])]
        function_rows.append({
            "name": r["name"], "table": r["table"], "symbol_index": r["table_index"],
            "section": r["section"], "file_offset": r["file_offset"], "width": r["width"],
            "end_exclusive": r["end_exclusive"],
            "size_bucket": "> 4096" if r["width"] > 4096 else "= 4096" if r["width"] == 4096 else "< 4096",
            "blocks": stats["blocks"], "instructions": stats["instructions"],
            "max_block_bytes": stats["max_block"], "indirect_transfers": stats["indirect"]})
    function_rows.sort(key=lambda r: (r["file_offset"], r["width"], r["table"], r["symbol_index"]))
    block_rows = sorted(({"file_offset": file_offset(x["start"]), "bytes": x["bytes"],
                          "instructions": x["instructions"]} for x in blocks),
                        key=lambda x: (x["file_offset"], x["bytes"]))
    check("block rows", len(block_rows), 52_473, checks)

    doc = {
        "schema": SCHEMA,
        "provenance": {**PR_BLOCKS, "path": MEASURE, "doc": DOC,
                       "method": "measure.py from the pinned commit, run here over a fresh "
                                 "tools/hdd-sqlite/build.sh ELF with " + version},
        "elf": {"bytes": len(blob), "sha256": ELF_SHA256},
        "decoder": {"version": version, "policy": "static symbol-guided heuristic; direct targets "
                    "accepted only inside the same extent; indirect transfers and jump tables unresolved"},
        "summary": {
            "function_entries": c["function_entries"], "positive_defined_mapped_rows": len(rows),
            "row_sum_bytes_all_rows": declared, "distinct_range_bytes": c["distinct_range_byte_sum"], "distinct_ranges": c["distinct_ranges"],
            "union_intervals": c["union_intervals"], "union_bytes": c["union_byte_sum"],
            "rows_lt_4096": b["lt_4096"]["symbol_rows"], "rows_gt_4096": b["gt_4096"]["symbol_rows"],
            "rows_eq_4096": b["eq_4096"]["symbol_rows"], "distinct_ranges_gt_4096": len(big_spans),
            "row_sum_bytes_gt_4096": b["gt_4096"]["row_sum_bytes"],
            "max_function_width": b["gt_4096"]["row_size_bytes"]["max"],
            "blocks": len(blocks), "valid_instruction_starts": diagnostics["valid_instruction_starts"],
            "unresolved_indirect_transfers": transfers["indirect"],
            "unresolved_direct_targets": transfers["unresolved_direct_targets"],
            "validated_in_function_direct_targets": transfers["validated_in_function_direct_targets"],
            "nop_padding_bytes": diagnostics["padding_instruction_bytes"]},
        "exclusions": audit["categories"],
        "checks": checks,
        "functions": function_rows,
        "blocks": block_rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    print(f"{len(checks)} checks matched; {len(function_rows)} functions, {len(block_rows)} blocks -> {args.out}")


if __name__ == "__main__":
    main()
