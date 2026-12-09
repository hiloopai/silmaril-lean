#!/usr/bin/env python3
"""Measure fresh Lean imports and reuse of the generated SQLite slice proofs."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import time


def run_phase(lean: str, folder: Path, name: str, imports: list[str], facts: list[str], timeout: int,
              source_root: str) -> dict:
    folder = folder.resolve()
    source = folder / f"{name}.lean"
    if name == "dependency-compile":
        source = Path(source_root) / "SqliteCFunctionsProof.lean"
        olean = source.with_suffix(".olean")
        body = ""
        argv = [lean, "-j1", "-DwarningAsError=true", "-DElab.async=false", "-DautoImplicit=false",
                "-DmaxRecDepth=1000000", "--root=" + source_root, "-o", str(olean), str(source)]
    elif name == "import":
        body = "\n".join(f"public import {item}" for item in imports)
    elif name == "first-proof":
        body = "\n".join([*(f"public import {item}" for item in imports), "", *facts])
    elif name == "proof-import":
        body = "public import SqliteCFunctionsProof"
    elif name == "reuse":
        body = "\n".join(["public import SqliteCFunctionsProof", "", *facts])
    else:
        body = "public import SqliteCFunctionsProof\n" + (facts[0] if facts else "#print axioms SqliteCFunctionsProof")
    if name != "dependency-compile":
        source.write_text("module\n\n" + body + "\n")
        olean = source.with_suffix(".olean")
        argv = [lean, "-j1", "-DwarningAsError=true", "-DElab.async=false", "-DautoImplicit=false",
                "-DmaxRecDepth=1000000", "--root=" + str(folder), "-o", str(olean), str(source)]
    started = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        repo_root = str(Path(source_root).parent)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), source_root,
                                                          str(Path(repo_root) / ".lake/build/lib/lean"),
                                                          os.environ.get("LEAN_PATH", "")]))
        completed = subprocess.run(argv, cwd=folder, env=env, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, timeout=timeout)
        status = "ok" if completed.returncode == 0 else "error"
    except subprocess.TimeoutExpired as error:
        completed = None
        status = "timeout"
        output = str(error)
    else:
        output = completed.stdout
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return {"phase": name, "status": status, "wall_seconds": time.perf_counter() - started,
            "user_seconds": after.ru_utime - before.ru_utime,
            "system_seconds": after.ru_stime - before.ru_stime,
            "peak_rss_kib": after.ru_maxrss, "argv": argv,
            "source": str(source), "olean": str(olean) if olean.is_file() else None,
            "output": output[-4000:]}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("proof_manifest", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--samples", type=int, default=1)
    args = parser.parse_args()
    receipt = json.loads(args.proof_manifest.read_text())
    source_root = str(Path(receipt["module"]).resolve().parent)
    args.out.mkdir(parents=True, exist_ok=True)
    rows = [r for r in receipt["rows"] if r["expected"] is not None]
    measurements = []
    compile_folder = args.out / "dependency-compile"
    compile_folder.mkdir(parents=True, exist_ok=True)
    dependency = run_phase(args.lean, compile_folder, "dependency-compile", [], [], args.timeout, source_root)
    dependency.update(sample=0, batch_start=0, batch_count=0, distinct_proved=0, union_bytes=0, decimal_mb=0)
    measurements.append(dependency)
    for sample in range(1, args.samples + 1):
        for start in range(0, len(rows), args.batch_size):
            batch = rows[start:start + args.batch_size]
            facts = [f"theorem checked_{i} : SqliteCFunctions.read {r['lo']} {r['length']} = some {r['expected']} := by decide +kernel"
                     for i, r in enumerate(batch, start)]
            folder = args.out / f"sample-{sample}" / f"batch-{start:04d}"
            folder.mkdir(parents=True, exist_ok=True)
            for phase, imports in (("import", ["SqliteCFunctions"]), ("first-proof", ["SqliteCFunctions"]),
                                   ("proof-import", ["SqliteCFunctionsProof"]), ("reuse", ["SqliteCFunctionsProof"]),
                                   ("audit", ["SqliteCFunctionsProof"])):
                phase_facts = facts if phase in {"first-proof", "reuse"} else []
                if phase == "audit" and batch:
                    phase_facts = [f"#print axioms SqliteCFunctions.{batch[0]['id']}_chunk_000"]
                row = run_phase(args.lean, folder, phase, imports, phase_facts, args.timeout, source_root)
                row.update(sample=sample, batch_start=start, batch_count=len(batch),
                           distinct_proved=len(batch), union_bytes=sum(r["length"] for r in batch),
                           decimal_mb=sum(r["length"] for r in batch) / 1_000_000)
                measurements.append(row)
                if row["status"] != "ok":
                    break
    (args.out / "measurements.json").write_text(json.dumps({"schema": "silmaril.hdd.sqlite-c-functions.measurements.v1",
                                                              "layout": receipt["layout"], "measurements": measurements}, indent=2) + "\n")
    print(args.out / "measurements.json")


if __name__ == "__main__":
    main()
