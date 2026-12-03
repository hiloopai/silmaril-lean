#!/usr/bin/env python3
"""Compile a generated store module by module and record per-module wall time and peak RSS.

Modules are compiled with the repository's `lean` (run under `lake env`) into a separate output
directory, in dependency order (`Registry.jsonl`), with at most `--jobs` processes at once, each
`lean -j<threads>`. A module starts as soon as its children are built. The output is one JSON
object per module and a summary line, on stdout or `--json`.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait


EXTRA: list[str] = []


def lean_path(extra: Path) -> str:
    parts = [str(extra)] + EXTRA + [p for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    return os.pathsep.join(parts)


def compile_one(store: Path, build: Path, module: str, threads: int, timeout: float | None) -> dict:
    rel = Path(*module.split("."))
    src = store / rel.with_suffix(".lean")
    olean = build / rel.with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=lean_path(build))
    cmd = ["lean", f"-j{threads}", "-R", str(store), "-o", str(olean),
           "-i", str(olean.with_suffix(".ilean")), str(src)]
    start = time.monotonic()
    with tempfile.TemporaryFile("w+") as log:
        proc = subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT, text=True)
        deadline = None if timeout is None else start + timeout
        status = "ok"
        while True:
            pid, code, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if deadline is not None and time.monotonic() > deadline:
                proc.kill()
                pid, code, usage = os.wait4(proc.pid, 0)
                status = "timeout"
                break
            time.sleep(0.005)
        proc.returncode = os.waitstatus_to_exitcode(code)
        wall = time.monotonic() - start
        if status == "ok" and proc.returncode != 0:
            status = "error"
        log.seek(0)
        err = log.read()
    rss_kib = usage.ru_maxrss
    p = None
    out = {"module": module, "status": status, "wall_s": round(wall, 3), "max_rss_kib": rss_kib,
           "source_bytes": src.stat().st_size}
    out["user_s"] = round(usage.ru_utime, 3)
    out["sys_s"] = round(usage.ru_stime, 3)
    if status != "ok":
        out["stderr"] = err
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("store", type=Path)
    ap.add_argument("build", type=Path, help="output directory for .olean files")
    ap.add_argument("--jobs", type=int, default=1, help="concurrent lean processes")
    ap.add_argument("--threads", type=int, default=1, help="lean -j per process")
    ap.add_argument("--timeout", type=float, default=None, help="per-module timeout in seconds")
    ap.add_argument("--only", action="append", default=[], help="build only these modules (deps must exist)")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--extra-path", action="append", default=[], help="more .olean roots (prebuilt imports)")
    args = ap.parse_args()
    EXTRA.extend(str(Path(p).resolve()) for p in args.extra_path)
    reg = [json.loads(line) for line in (args.store / "Registry.jsonl").read_text().splitlines() if line]
    names = {r["module"] for r in reg}

    def children(r: dict) -> list[str]:
        if "children" in r:
            return [c for c in r["children"] if c in names]
        src = args.store / Path(*r["module"].split(".")).with_suffix(".lean")
        imports = re.findall(r"^public import (\S+)$", src.read_text(), re.M)
        return [m for m in imports if m in names]

    deps = {r["module"]: children(r) for r in reg}
    todo = [r["module"] for r in reg if not args.only or r["module"] in args.only]
    done: set[str] = {m for m in deps if m not in todo}
    results = []
    t0 = time.monotonic()
    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        pending = list(todo)
        while pending or running:
            ready = [m for m in pending if all(d in done for d in deps[m])]
            while ready and len(running) < args.jobs and not failed:
                m = ready.pop(0)
                pending.remove(m)
                rel = time.monotonic() - t0
                running[pool.submit(compile_one, args.store, args.build, m, args.threads, args.timeout)] = (m, rel)
            if not running:
                break
            fin, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in fin:
                m, started = running.pop(f)
                r = f.result()
                r["start_s"] = round(started, 3)
                r["end_s"] = round(time.monotonic() - t0, 3)
                results.append(r)
                if r["status"] == "ok":
                    done.add(m)
                else:
                    failed = True
                    print(r.get("stderr", "")[-4000:], file=sys.stderr)
    total = time.monotonic() - t0
    summary = {"summary": True, "wall_s": round(total, 3), "modules": len(results),
               "ok": all(r["status"] == "ok" for r in results) and len(results) == len(todo),
               "jobs": args.jobs, "threads": args.threads,
               "sum_module_s": round(sum(r["wall_s"] for r in results), 3),
               "max_rss_kib": max((r["max_rss_kib"] or 0) for r in results) if results else 0}
    lines = [json.dumps(r) for r in results] + [json.dumps(summary)]
    if args.json:
        args.json.write_text("\n".join(lines) + "\n")
    else:
        print("\n".join(lines))
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
