#!/usr/bin/env python3
"""Time-to-proof benchmark: `file => BLAKE3 digest` for 4 KiB, 1 KiB and 512-byte page layouts.

For each configuration the script generates a store with `scripts/blake3-layout/blake3_layout.py`
(timed), then compiles every generated module cold into a fresh output directory with
`build_store.py` (shared library modules prebuilt, not timed), `--jobs` processes of `lean -j1`.
It records total wall time, the leaf / branch / root phases of the schedule, the sum of module
times, per-process peak RSS and an estimate of peak concurrent RSS. With `--root-only` it also
rebuilds only the root module against the built children. With `--baseline` it times the
existing checked-file loader `blake3_pages_def` on the same file in one module.

Run under `lake env` from the repository root after building
`Silmaril.Crypto.Blake3.Layout.Thms` and `Silmaril.Crypto.Blake3.Page.Include.Elab`:

    lake env python3 -I scripts/blake3-layout/bench/bench.py --input build/sqlite-hdd/pilot/libsqlite3.so \\
      --out build/blake3-layout-bench --trials 3 --jobs 20 --root-only --baseline > results.jsonl
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time

REPO = Path(__file__).resolve().parents[3]
TOOL = REPO / "scripts/blake3-layout"
sys.path.insert(0, str(TOOL))
from reference import Tree  # noqa: E402


def run_timed(cmd: list[str], cwd: Path | None = None, timeout: float | None = None) -> dict:
    start = time.monotonic()
    with tempfile.TemporaryFile("w+") as log:
        proc = subprocess.Popen(cmd, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, text=True)
        status = "ok"
        while True:
            pid, code, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if timeout is not None and time.monotonic() - start > timeout:
                proc.kill()
                pid, code, usage = os.wait4(proc.pid, 0)
                status = "timeout"
                break
            time.sleep(0.01)
        wall = time.monotonic() - start
        if status == "ok" and os.waitstatus_to_exitcode(code) != 0:
            status = "error"
        log.seek(0)
        out = log.read()
    return {"status": status, "wall_s": round(wall, 3), "user_s": round(usage.ru_utime, 3),
            "sys_s": round(usage.ru_stime, 3), "max_rss_kib": usage.ru_maxrss, "log_tail": out[-2000:]}


def peak_concurrent_rss(mods: list[dict]) -> int:
    events = []
    for m in mods:
        events.append((m["start_s"], m["max_rss_kib"] or 0))
        events.append((m["end_s"], -(m["max_rss_kib"] or 0)))
    cur = best = 0
    for _, delta in sorted(events, key=lambda e: (e[0], e[1])):
        cur += delta
        best = max(best, cur)
    return best


def phases(mods: list[dict]) -> dict:
    def span(pred):
        sel = [m for m in mods if pred(m["module"])]
        if not sel:
            return None
        return {"start_s": min(m["start_s"] for m in sel), "end_s": max(m["end_s"] for m in sel),
                "modules": len(sel), "sum_s": round(sum(m["wall_s"] for m in sel), 3),
                "mean_s": round(sum(m["wall_s"] for m in sel) / len(sel), 3),
                "max_s": max(m["wall_s"] for m in sel),
                "user_s": round(sum(m["user_s"] for m in sel), 3),
                "sys_s": round(sum(m["sys_s"] for m in sel), 3)}
    leaf = lambda name: ".Leaf_" in name
    tile = lambda name: ".Tile_" in name
    bridge = lambda name: name.endswith(".Hdd")
    return {"leaf": span(leaf), "branch": span(tile),
            "root": span(lambda name: not leaf(name) and not tile(name) and not bridge(name)),
            "bridge": span(bridge)}


def build(store: Path, build_dir: Path, jobs: int, timeout: float | None, only: list[str] | None = None,
          seed: Path | None = None, threads: int = 1) -> dict:
    if seed is not None:
        shutil.copytree(seed, build_dir)
    cmd = [sys.executable, "-I", str(TOOL / "build_store.py"), str(store), str(build_dir), "--jobs", str(jobs),
           "--threads", str(threads)]
    if timeout:
        cmd += ["--timeout", str(timeout)]
    for m in only or []:
        cmd += ["--only", m]
    out_json = build_dir.with_suffix(".jsonl")
    cmd += ["--json", str(out_json)]
    subprocess.run(cmd, capture_output=True, text=True)
    rows = [json.loads(line) for line in out_json.read_text().splitlines() if line]
    summary = rows[-1]
    mods = rows[:-1]
    return {"summary": summary, "modules": mods}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--input", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--label", default=None, help="input label in the output (default: file name)")
    ap.add_argument("--layouts", default="4096,1024,512")
    ap.add_argument("--modes", default="staged,staged-serial,direct")
    ap.add_argument("--leaf-bytes", default="32768", help="comma-separated grouping sweep")
    ap.add_argument("--fanout", type=int, default=4)
    ap.add_argument("--batch-bytes", type=int, default=None)
    ap.add_argument("--literal-bytes", type=int, default=None)
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--jobs", default="20", help="comma-separated process budgets")
    ap.add_argument("--threads", type=int, default=1, help="lean -j per process")
    ap.add_argument("--timeout", type=float, default=None, help="per-module timeout (s)")
    ap.add_argument("--root-only", action="store_true")
    ap.add_argument("--baseline", action="store_true", help="also time blake3_pages_def on the input")
    ap.add_argument("--baseline-threads", default="1")
    ap.add_argument("--hdd", action="store_true",
                    help="staged mode: also build the HDD store of the same bytes and prove its `File` digest")
    args = ap.parse_args()

    data = args.input.read_bytes()
    label = args.label or args.input.name
    digest = Tree(data).digest().hex()
    lean = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    commit = subprocess.run(["git", "rev-parse", "--short=10", "HEAD"], cwd=REPO, capture_output=True,
                            text=True).stdout.strip()
    env = {"schema": "silmaril.blake3-layout-bench", "kind": "env", "input": label, "size": len(data),
           "blake3": digest, "nproc": os.cpu_count(), "lean": lean, "commit": commit,
           "kernel": platform.release(), "python": platform.python_version(),
           "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    print(json.dumps(env), flush=True)
    args.out.mkdir(parents=True, exist_ok=True)

    for leaf_bytes in [int(x) for x in args.leaf_bytes.split(",")]:
        for page in [int(x) for x in args.layouts.split(",")]:
            for mode in args.modes.split(","):
                tag = f"{label}-p{page}-{mode}-l{leaf_bytes}"
                store = args.out / tag
                if store.exists():
                    shutil.rmtree(store)
                gen = [sys.executable, "-I", str(TOOL / "blake3_layout.py"), str(args.input), str(store),
                       "--name", "Bench", "--page-size", str(page), "--leaf-bytes", str(leaf_bytes),
                       "--fanout", str(args.fanout), "--layout", "hierarchical", "--mode", mode]
                if args.batch_bytes:
                    gen += ["--batch-bytes", str(args.batch_bytes)]
                if args.literal_bytes and args.literal_bytes < page:
                    gen += ["--literal-bytes", str(args.literal_bytes)]
                hdd_seed = None
                if args.hdd and mode == "staged":
                    hstore = args.out / f"{label}-hdd{page}-l{leaf_bytes}"
                    hdd_seed = args.out / f"{label}-hdd{page}-l{leaf_bytes}-build"
                    for d in (hstore, hdd_seed):
                        if d.exists():
                            shutil.rmtree(d)
                    hg = run_timed([sys.executable, str(REPO / "tools/lean-hdd/lean_hdd.py"), "generate",
                                    str(args.input), str(hstore), "--name", "BenchHdd", "--page-size", str(page),
                                    "--leaf-bytes", str(leaf_bytes), "--fanout", str(args.fanout),
                                    "--layout", "hierarchical", "--source-id", label])
                    if hg["status"] != "ok":
                        raise SystemExit(hg["log_tail"])
                    hb = build(hstore, hdd_seed, max(int(x) for x in args.jobs.split(",")), args.timeout)
                    print(json.dumps({"schema": "silmaril.blake3-layout-bench", "kind": "hdd-store", "input": label,
                                      "page_size": page, "leaf_bytes": leaf_bytes, "ok": hb["summary"]["ok"],
                                      "generate_wall_s": hg["wall_s"], "build_wall_s": hb["summary"]["wall_s"],
                                      "modules": len(hb["modules"]), "max_proc_rss_kib": hb["summary"]["max_rss_kib"]}),
                          flush=True)
                    gen += ["--hdd-module", "Generated.LeanHdd.BenchHdd"]
                g = run_timed(gen)
                if g["status"] != "ok":
                    raise SystemExit(g["log_tail"])
                manifest = json.loads((store / "Store.json").read_text())
                assert manifest["blake3"] == digest
                src_bytes = sum(p.stat().st_size for p in store.rglob("*.lean"))
                for jobs in [int(x) for x in args.jobs.split(",")]:
                    for trial in range(args.trials):
                        bdir = args.out / f"{tag}-j{jobs}-t{trial}"
                        if bdir.exists():
                            shutil.rmtree(bdir)
                        r = build(store, bdir, jobs, args.timeout, seed=hdd_seed, threads=args.threads)
                        mods = r["modules"]
                        row = {"schema": "silmaril.blake3-layout-bench", "kind": "build", "input": label,
                               "page_size": page, "mode": mode, "leaf_bytes": leaf_bytes, "fanout": args.fanout,
                               "batch_bytes": args.batch_bytes or leaf_bytes,
                               "literal_bytes": args.literal_bytes if args.literal_bytes and args.literal_bytes < page else page,
                               "jobs": jobs, "threads": args.threads, "trial": trial, "ok": r["summary"]["ok"],
                               "generate_wall_s": g["wall_s"], "generate_rss_kib": g["max_rss_kib"],
                               "modules": len(mods), "source_bytes": src_bytes,
                               "olean_bytes": sum(p.stat().st_size for p in (bdir / "Generated" / "Blake3Layout").rglob("*.olean")),
                               "hdd_bridge": hdd_seed is not None,
                               "build_wall_s": r["summary"]["wall_s"], "sum_module_s": r["summary"]["sum_module_s"],
                               "user_s": round(sum(m["user_s"] for m in mods), 3),
                               "sys_s": round(sum(m["sys_s"] for m in mods), 3),
                               "max_proc_rss_kib": r["summary"]["max_rss_kib"],
                               "peak_concurrent_rss_kib": peak_concurrent_rss(mods),
                               "phases": phases(mods),
                               "total_wall_s": round(g["wall_s"] + r["summary"]["wall_s"], 3)}
                        if not row["ok"]:
                            row["errors"] = [m.get("stderr", "")[-1500:] for m in mods if m["status"] != "ok"]
                        print(json.dumps(row), flush=True)
                        if args.root_only and row["ok"]:
                            root_mod = manifest["module"]
                            if hdd_seed is not None:
                                (bdir / Path(*f"{root_mod}.Hdd".split(".")).with_suffix(".olean")).unlink()
                            for rt in range(args.trials):
                                olean = bdir / Path(*root_mod.split(".")).with_suffix(".olean")
                                olean.unlink()
                                rr = build(store, bdir, 1, args.timeout, only=[root_mod])
                                m = rr["modules"][0]
                                print(json.dumps({"schema": "silmaril.blake3-layout-bench", "kind": "root-only",
                                                  "input": label, "page_size": page, "mode": mode,
                                                  "leaf_bytes": leaf_bytes, "trial": rt, "ok": m["status"] == "ok",
                                                  "wall_s": m["wall_s"], "user_s": m["user_s"], "sys_s": m["sys_s"],
                                                  "max_rss_kib": m["max_rss_kib"]}), flush=True)
                        if trial < args.trials - 1 or not args.root_only:
                            shutil.rmtree(bdir)

    if args.baseline:
        bdir = args.out / f"{label}-baseline"
        if bdir.exists():
            shutil.rmtree(bdir)
        bdir.mkdir()
        shutil.copyfile(args.input, bdir / "input.bin")
        cap = max(len(data), 1)
        (bdir / "Baseline.lean").write_text(
            "module\n\npublic import Silmaril.Crypto.Blake3.Page.Include.Elab\n\nnamespace Baseline\n\n"
            "set_option maxHeartbeats 0\n\n"
            f"blake3_pages_def fx from_file \"input.bin\"\n  blake3 \"{digest}\" max_bytes {cap}\n\n"
            "end Baseline\n")
        for threads in [int(x) for x in args.baseline_threads.split(",")]:
            for trial in range(args.trials):
                r = run_timed(["lean", f"-j{threads}", "-R", str(bdir), "-o", str(bdir / "Baseline.olean"),
                               str(bdir / "Baseline.lean")])
                print(json.dumps({"schema": "silmaril.blake3-layout-bench", "kind": "baseline",
                                  "loader": "blake3_pages_def (PagedBytes ChunkPage, PageChunk.cvSwar per chunk)",
                                  "input": label, "threads": threads, "trial": trial, "ok": r["status"] == "ok",
                                  "wall_s": r["wall_s"], "user_s": r["user_s"], "sys_s": r["sys_s"],
                                  "max_rss_kib": r["max_rss_kib"]}), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
