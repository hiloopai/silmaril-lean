#!/usr/bin/env python3
"""Summarize one completed HDD benchmark and the checked-in generated stores."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import statistics
import subprocess


SECTORS = (512, 1024, 4096)
CASES = (
    "aligned-512", "unaligned-512", "elf-magic", "elf-machine", "elf-entry",
    "elf-program-offset", "elf-section-offset", "cross-all", "no-op", "zero", "padding",
)
PHASES = ("import", "first-proof", "proof-import", "reuse", "audit")


def byte_total(path: Path, predicate) -> int:
    return sum(item.stat().st_size for item in path.rglob("*") if item.is_file() and predicate(item))


def pack_size(base: str) -> int:
    revision_range = f"{base}..HEAD"
    result = subprocess.run(
        ["git", "pack-objects", "--stdout", "--revs", "--delta-base-offset"],
        input=(revision_range + "\n").encode(), capture_output=True, check=True,
    )
    return len(result.stdout)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--stores", type=Path, default=Path("examples/lean-hdd-sqlite/stores"))
    parser.add_argument("--base", default="codex/hdd-integration-base")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    run = json.loads((args.results / "run.json").read_text())
    rows = [json.loads(line) for line in (args.results / "measurements.jsonl").read_text().splitlines()]
    statuses = {row["status"] for row in rows}
    if statuses != {"ok"}:
        raise SystemExit(f"benchmark contains non-ok statuses: {sorted(statuses)}")
    expected_cases = set(CASES)
    observed_cases = {row["case"] for row in rows if row.get("case") in CASES}
    if observed_cases != expected_cases:
        raise SystemExit(f"benchmark cases differ: {sorted(observed_cases)}")
    observed_sectors = {row["sector_bytes"] for row in rows if "sector_bytes" in row}
    if observed_sectors != set(SECTORS):
        raise SystemExit(f"benchmark sectors differ: {sorted(observed_sectors)}")

    stores = {}
    for sector in SECTORS:
        store = args.stores / str(sector)
        lean_bytes = byte_total(store, lambda path: path.suffix == ".lean")
        manifest_bytes = byte_total(store, lambda path: path.suffix == ".toml" or path.name == "Registry.jsonl")
        total_bytes = byte_total(store, lambda path: True)
        import tomllib
        with (store / "Store.toml").open("rb") as stream:
            metadata = tomllib.load(stream)
        stores[str(sector)] = {
            "files": sum(1 for path in store.rglob("*") if path.is_file()),
            "lean_source_bytes": lean_bytes,
            "manifest_bytes": manifest_bytes,
            "total_bytes": total_bytes,
            "height": metadata["height"],
            "nonzero_page_count": metadata["nonzero_page_count"],
            "nonzero_byte_count": metadata["nonzero_byte_count"],
            "leaf_bytes": metadata["layout"]["leaf_bytes"],
            "fanout": metadata["layout"]["fanout"],
        }

    slices = {}
    for case in CASES:
        case_rows = [row for row in rows if row.get("case") == case and row.get("phase") == "first-proof"]
        by_sector = {}
        for sector in SECTORS:
            selected = [row for row in case_rows if row["sector_bytes"] == sector]
            by_sector[str(sector)] = {
                "sector_blocks": sorted({row["sector_blocks"] for row in selected}),
                "leaf_target_blocks": sorted({row["leaf_target_blocks"] for row in selected}),
                "profiles": sorted({row["profile"] for row in selected}),
                "first_proof_wall_seconds_median": statistics.median(row["wall_seconds"] for row in selected),
            }
        slices[case] = by_sector

    phases = {}
    for phase in PHASES:
        phase_rows = [row for row in rows if row.get("phase") == phase]
        phases[phase] = {
            "rows": len(phase_rows),
            "wall_seconds_median": statistics.median(row["wall_seconds"] for row in phase_rows),
            "peak_rss_kib_max": max(row["peak_rss_kib"] for row in phase_rows),
        }

    measured_head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    result = {
        "schema": "silmaril.lean-hdd.sqlite-benchmark-summary.v1",
        "input": run["input"],
        "benchmark": {
            "rows": len(rows),
            "all_statuses": sorted(statuses),
            "cases": list(CASES),
            "sectors": list(SECTORS),
            "profiles": sorted({row["profile"] for row in rows if "profile" in row}),
            "phases": phases,
            "slices": slices,
            "wide_nat_rows": sum(1 for row in rows if row.get("phase") == "wide-operands"),
        },
        "stores": stores,
        "git": {
            "base": args.base,
            "measured_head": measured_head,
            "packed_delta_estimate_bytes": pack_size(args.base),
        },
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
