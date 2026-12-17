#!/usr/bin/env python3
"""Generate, verify, and compile the pinned SQLite amalgamation HDD store."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time
import tomllib


REPO = Path(__file__).resolve().parents[3]
SOURCE = REPO / "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c"
GENERATOR = REPO / "tools/lean-hdd/lean_hdd.py"
PAGE_SIZE = 4096
LEAF_BYTES = 32768
FANOUT = 4
WORKERS = 4
EXPECTED_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
SQLITE_SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def timed(argv: list[str], *, env: dict[str, str] | None = None) -> dict[str, object]:
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.perf_counter()
    completed = subprocess.run(argv, cwd=REPO, env=env, check=False)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return {
        "argv": argv,
        "status": "ok" if completed.returncode == 0 else "error",
        "returncode": completed.returncode,
        "wall_seconds": time.perf_counter() - started,
        "cpu_user_seconds": after.ru_utime - before.ru_utime,
        "cpu_sys_seconds": after.ru_stime - before.ru_stime,
        "peak_rss_kib": after.ru_maxrss,
    }


def module_rows(store: Path) -> list[dict[str, object]]:
    return [json.loads(line) for line in (store / "Registry.jsonl").read_text().splitlines()]


def topology(store: Path, rows: list[dict[str, object]]) -> dict[str, object]:
    counts: dict[str, int] = {"leaf_blob": 0, "root": 0}
    branch_levels: dict[str, int] = {}
    source_bytes = 0
    for row in rows:
        counts[str(row["kind"])] = counts.get(str(row["kind"]), 0) + 1
        metadata = tomllib.loads((store / str(row["metadata_path"])).read_text())
        if row["kind"] == "branch":
            key = str(metadata["level"])
            branch_levels[key] = branch_levels.get(key, 0) + 1
        source_bytes += (store / str(row["source_path"])).stat().st_size
    return {"counts": counts, "branch_levels": branch_levels, "lean_source_bytes": source_bytes}


def level(row: dict[str, object], store: Path) -> int:
    if row["kind"] == "root":
        return 99
    metadata = tomllib.loads((store / str(row["metadata_path"])).read_text())
    return int(metadata["level"])


def compile_module(store: Path, output: Path, row: dict[str, object], lean: str) -> dict[str, object]:
    source = store / str(row["source_path"])
    target = output / source.relative_to(store)
    target = target.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    command = [
        lean,
        "--root=" + str(store),
        "-j1",
        "-DwarningAsError=true",
        "-DautoImplicit=false",
        "-DElab.async=false",
        "-M2048",
        "-o",
        str(target),
        str(source),
    ]
    started = time.perf_counter()
    process = subprocess.Popen(
        command,
        cwd=REPO,
        env=dict(os.environ, LEAN_PATH=os.pathsep.join((str(output), str(store), str(REPO / ".lake/build/lib/lean")))),
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        text=True,
    )
    peak_rss = 0
    while process.poll() is None:
        try:
            status = (Path(f"/proc/{process.pid}/status")).read_text()
            peak_rss = max(
                peak_rss,
                max(
                    int(line.split()[1])
                    for line in status.splitlines()
                    if line.startswith(("VmRSS:", "VmHWM:"))
                ),
            )
        except (FileNotFoundError, ValueError):
            pass
        time.sleep(0.005)
    error = process.stderr.read()
    return {
        "module": row["module"],
        "source": str(source),
        "status": "ok" if process.returncode == 0 else "error",
        "returncode": process.returncode,
        "wall_seconds": time.perf_counter() - started,
        "peak_rss_kib": peak_rss,
        "olean_bytes": target.stat().st_size if target.is_file() else 0,
        "stderr": error,
    }


def compile_store(store: Path, output: Path) -> dict[str, object]:
    output.mkdir(parents=True, exist_ok=False)
    rows = module_rows(store)
    lean = os.environ.get("LEAN", "lean")
    results: list[dict[str, object]] = []
    started = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    for current_level in sorted({level(row, store) for row in rows}):
        batch = [row for row in rows if level(row, store) == current_level]
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            futures = [pool.submit(compile_module, store, output, row, lean) for row in batch]
            for future in as_completed(futures):
                result = future.result()
                results.append({"level": current_level, **result})
                if result["status"] != "ok":
                    raise RuntimeError(result["stderr"])
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    summary = {
        "status": "ok",
        "modules": len(results),
        "workers": WORKERS,
        "per_process_lean_threads": 1,
        "wall_seconds": time.perf_counter() - started,
        "cpu_user_seconds": after.ru_utime - before.ru_utime,
        "cpu_sys_seconds": after.ru_stime - before.ru_stime,
        "peak_rss_kib": max(int(result["peak_rss_kib"]) for result in results),
        "olean_bytes": sum(int(result["olean_bytes"]) for result in results),
    }
    (output / "compile-results.json").write_text(json.dumps({"summary": summary, "results": results}, indent=2) + "\n")
    return summary


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} OUTPUT_DIR", file=sys.stderr)
        return 2
    output = Path(sys.argv[1]).resolve()
    store = output / "store"
    output.mkdir(parents=True, exist_ok=False)
    source_bytes = SOURCE.read_bytes()
    source_hash = hashlib.sha256(source_bytes).hexdigest()
    if source_hash != EXPECTED_SHA256 or SQLITE_SOURCE_ID.encode() not in source_bytes:
        raise RuntimeError("vendored SQLite amalgamation does not match the pinned source")
    common = [sys.executable, str(GENERATOR)]
    options = [
        "--name", "Sqlite35401", "--page-size", str(PAGE_SIZE),
        "--leaf-bytes", str(LEAF_BYTES), "--fanout", str(FANOUT),
        "--layout", "hierarchical", "--source-id", "sqlite-amalgamation-3540100/sqlite3.c",
        "--provenance", "release=3.54.1",
        "--provenance", "sqlite_source_id=" + SQLITE_SOURCE_ID,
        "--provenance", "source_git=b95e373a65c5e4f70d4a8caf90a6ce77afb768e9",
    ]
    env = dict(os.environ, PYTHONPATH=str(GENERATOR.parent))
    generation = timed(common + ["generate", str(SOURCE), str(store), *options], env=env)
    if generation["status"] != "ok":
        return 1
    verification = timed(common + ["verify", str(SOURCE), str(store)], env=env)
    if verification["status"] != "ok":
        return 1
    compile_summary = compile_store(store, output / "compiled")
    rows = module_rows(store)
    root = tomllib.loads((store / "Store.toml").read_text())
    report = {
        "source": {"path": str(SOURCE.relative_to(REPO)), "bytes": SOURCE.stat().st_size, "sha256": source_hash},
        "geometry": {"page_size": PAGE_SIZE, "leaf_bytes": LEAF_BYTES, "fanout": FANOUT, "layout": "hierarchical"},
        "generation": generation,
        "verification": verification,
        "store": {"blake3": root["blake3"], "layout": root["layout"], "exact_byte_size": root["exact_byte_size"], **topology(store, rows)},
        "compile": compile_summary,
    }
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
