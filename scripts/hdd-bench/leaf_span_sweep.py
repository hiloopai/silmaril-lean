#!/usr/bin/env python3
"""Run bounded, separately scoped Lean HDD leaf-span generation experiments.

The driver writes generated stores and logs below --output. It never writes
generated fixtures into the repository. Each case gets a fresh directory and
records absolute source ranges, occupancy, topology, source bytes, and the
GNU time wall/RSS line for the generator. Lean build and slice measurements
are intentionally supplied as an explicit command so callers can keep their
chosen import profile and concurrency visible in the resulting record.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import tomllib


HERE = Path(__file__).resolve().parents[2]
DEFAULT_SECTORS = (512, 1024, 4096)
DEFAULT_SPANS = (32 * 1024, 64 * 1024, 128 * 1024, 256 * 1024)


def positive(text: str) -> int:
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def list_arg(text: str) -> tuple[int, ...]:
    values = tuple(dict.fromkeys(positive(part) for part in text.split(",")))
    if not values:
        raise argparse.ArgumentTypeError("expected a comma-separated list")
    return values


def digest(path: Path) -> tuple[int, str, int]:
    sha = hashlib.sha256()
    size = 0
    nonzero = 0
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            size += len(block)
            nonzero += sum(byte != 0 for byte in block)
            sha.update(block)
    return size, sha.hexdigest(), nonzero


def time_row(path: Path) -> tuple[float | None, int | None]:
    if not path.is_file():
        return None, None
    fields = path.read_text(encoding="utf-8").split()
    if len(fields) != 2:
        return None, None
    return float(fields[0]), int(fields[1])


def inventory(store: Path) -> dict[str, int]:
    sources = list(store.rglob("*.lean"))
    oleans = list(store.rglob("*.olean"))
    source_sizes = [path.stat().st_size for path in sources]
    return {
        "lean_source_files": len(sources),
        "lean_source_bytes": sum(source_sizes),
        "max_source_module_bytes": max(source_sizes, default=0),
        "olean_files": len(oleans),
        "olean_bytes": sum(path.stat().st_size for path in oleans),
    }


def topology(store: Path) -> dict[str, int]:
    registry = store / "Registry.jsonl"
    rows = [json.loads(line) for line in registry.read_text().splitlines() if line]
    leaves = sum(row["kind"] == "leaf_blob" for row in rows)
    branches = sum(row["kind"] in ("branch", "root") for row in rows)
    with (store / "Store.toml").open("rb") as source:
        metadata = tomllib.load(source)
    return {
        "modules": len(rows),
        "leaf_modules": leaves,
        "branch_modules": branches,
        "height": metadata["height"],
        "stored_sectors": metadata["nonzero_page_count"],
        "stored_bytes": metadata["nonzero_byte_count"],
        "logical_bytes": metadata["exact_byte_size"],
    }


def run_case(args, source: Path, size: int, sha: str, nonzero: int,
             sector: int, span: int, output: Path) -> dict:
    name = f"S{sector}L{span}"
    store = output / name
    generator_log = output / f"{name}.generator.log"
    generator_time = output / f"{name}.generator.time"
    command = [
        args.python,
        "-B",
        str(args.generator),
        "generate",
        str(source),
        str(store),
        "--name",
        f"SqliteS{sector}L{span}",
        "--page-size",
        str(sector),
        "--leaf-bytes",
        str(span),
        "--fanout",
        str(args.fanout),
        "--layout",
        "hierarchical",
        "--source-id",
        args.source_id,
    ]
    for key, value in args.provenance.items():
        command.extend(("--provenance", f"{key}={value}"))
    started = time.monotonic()
    status = "ok"
    try:
        with generator_log.open("w", encoding="utf-8") as log:
            subprocess.run(
                [args.gnu_time, "-f", "%e %M", "-o", str(generator_time), "--", *command],
                cwd=HERE,
                stdout=log,
                stderr=subprocess.STDOUT,
                timeout=args.timeout,
                check=True,
            )
    except subprocess.TimeoutExpired:
        status = "timeout"
    except subprocess.CalledProcessError:
        status = "error"
    wall, rss = time_row(generator_time)
    row = {
        "status": status,
        "sector_bytes": sector,
        "leaf_bytes": span,
        "fanout": args.fanout,
        "jobs": args.jobs,
        "source_bytes": size,
        "source_nonzero_bytes": nonzero,
        "source_density": nonzero / size if size else 0.0,
        "source_sha256": sha,
        "generator_wall_seconds": wall if wall is not None else time.monotonic() - started,
        "generator_peak_rss_kib": rss,
        "output": str(store),
    }
    if status == "ok":
        row.update(inventory(store))
        row.update(topology(store))
    return row


def main(args: argparse.Namespace) -> int:
    args.output.mkdir(parents=True, exist_ok=False)
    source = args.input
    temporary_source = None
    if args.synthetic_bytes:
        temporary_source = tempfile.NamedTemporaryFile(prefix="hdd-sweep-", delete=False)
        with temporary_source as target:
            threshold = int(args.synthetic_density * 1_000_000)
            for offset in range(0, args.synthetic_bytes, 4096):
                block = bytearray()
                for index in range(4096):
                    position = offset + index
                    selected = (position * 1103515245 + 12345) % 1_000_000 < threshold
                    value = (position * 131 + 17) & 255
                    block.append(value if selected and value else (1 if selected else 0))
                target.write(block[: min(4096, args.synthetic_bytes - offset)])
        source = Path(temporary_source.name)
    if source is None:
        raise SystemExit("one of --input or --synthetic-bytes is required")
    size, sha, nonzero = digest(source)
    config = {
        "schema": 1,
        "input": {"path": str(source), "bytes": size, "sha256": sha,
                  "nonzero_bytes": nonzero,
                  "density": nonzero / size if size else 0.0},
        "generator": str(args.generator),
        "fanout": args.fanout,
        "jobs": args.jobs,
        "host": {"cpu_count": os.cpu_count(), "platform": os.uname().sysname},
        "cases": [],
    }
    (args.output / "run.json").write_text(json.dumps(config, indent=2) + "\n")
    rows = []
    try:
        for span in args.spans:
            if span % max(args.sectors) != 0:
                raise SystemExit(f"leaf span {span} is not a multiple of the largest sector")
            for sector in args.sectors:
                row = run_case(args, source, size, sha, nonzero, sector, span, args.output)
                rows.append(row)
                print(json.dumps(row, sort_keys=True), flush=True)
    finally:
        config["cases"] = rows
        (args.output / "run.json").write_text(json.dumps(config, indent=2) + "\n")
        if temporary_source is not None:
            Path(temporary_source.name).unlink(missing_ok=True)
    return int(any(row["status"] != "ok" for row in rows))


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--input", type=Path)
parser.add_argument("--synthetic-bytes", type=positive)
parser.add_argument("--synthetic-density", type=float, default=1.0)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--generator", type=Path, required=True)
parser.add_argument("--python", default="python3")
parser.add_argument("--gnu-time", default="/usr/bin/time")
parser.add_argument("--sectors", type=list_arg, default=DEFAULT_SECTORS)
parser.add_argument("--spans", type=list_arg, default=DEFAULT_SPANS)
parser.add_argument("--fanout", type=positive, default=4)
parser.add_argument("--jobs", type=positive, default=1)
parser.add_argument("--timeout", type=positive, default=120)
parser.add_argument("--source-id", default="sweep-input")
parser.add_argument("--provenance", action="append", default=[])
args = parser.parse_args()
args.provenance = dict(item.split("=", 1) for item in args.provenance)
if args.input is not None and args.synthetic_bytes is not None:
    parser.error("choose one of --input and --synthetic-bytes")
if not 0.0 <= args.synthetic_density <= 1.0:
    parser.error("--synthetic-density must be between 0 and 1")
raise SystemExit(main(args))
