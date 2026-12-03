#!/usr/bin/env python3
"""Summarize `bench.py` JSON Lines into Markdown tables (medians over trials, with ranges)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from statistics import median


def fmt(xs: list[float]) -> str:
    if not xs:
        return "—"
    if len(xs) == 1:
        return f"{xs[0]:.2f}"
    return f"{median(xs):.2f} ({min(xs):.2f}–{max(xs):.2f})"


def gib(kib: float) -> str:
    return f"{kib / 1048576:.1f}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="+", type=Path)
    args = ap.parse_args()
    rows = []
    for f in args.files:
        rows += [json.loads(line) for line in f.read_text().splitlines() if line.strip() and not line.startswith("#")]
    envs = [r for r in rows if r.get("kind") == "env"]
    for e in envs:
        print(f"<!-- input {e['input']}: {e['size']} bytes, BLAKE3 {e['blake3']}, nproc {e['nproc']}, "
              f"{e['lean']}, commit {e['commit']}, {e['date']} -->")
    builds = [r for r in rows if r.get("kind") == "build"]
    keys = []
    for r in builds:
        k = (r["input"], r["leaf_bytes"], r["page_size"], r["mode"], r["jobs"], r.get("hdd_bridge", False),
             r.get("batch_bytes"), r.get("literal_bytes"))
        if k not in keys:
            keys.append(k)
    print("| Input | Leaf module | Page | Mode | Jobs | Modules | Total wall s | Generate s | Build wall s | "
          "Leaf phase end s | Branch phase s | Root s | Bridge s | Σ module s | user s | sys s | Proc RSS GiB | "
          "Peak conc. RSS GiB | OK |")
    print("|" + "---|" * 19)
    for k in keys:
        sel = [r for r in builds if (r["input"], r["leaf_bytes"], r["page_size"], r["mode"], r["jobs"],
                                     r.get("hdd_bridge", False), r.get("batch_bytes"), r.get("literal_bytes")) == k]
        ph = lambda name, field: [r["phases"][name][field] for r in sel if r["phases"].get(name)]
        branch = [r["phases"]["branch"]["end_s"] - r["phases"]["branch"]["start_s"] for r in sel
                  if r["phases"].get("branch")]
        mode = k[3] + (" + HDD bridge" if k[5] else "")
        if k[7] and k[7] != k[2]:
            mode += f", {k[7]} B literals"
        if k[6] and k[6] != k[1]:
            mode += f", {k[6]} B batches"
        print(f"| {k[0]} | {k[1] // 1024} KiB | {k[2]} | {mode} | {k[4]} | {sel[0]['modules']} | "
              f"{fmt([r['total_wall_s'] for r in sel])} | {fmt([r['generate_wall_s'] for r in sel])} | "
              f"{fmt([r['build_wall_s'] for r in sel])} | {fmt(ph('leaf', 'end_s'))} | {fmt(branch)} | "
              f"{fmt(ph('root', 'max_s'))} | {fmt(ph('bridge', 'max_s'))} | "
              f"{fmt([r['sum_module_s'] for r in sel])} | {fmt([r['user_s'] for r in sel])} | "
              f"{fmt([r['sys_s'] for r in sel])} | {gib(max(r['max_proc_rss_kib'] for r in sel))} | "
              f"{gib(max(r['peak_concurrent_rss_kib'] for r in sel))} | "
              f"{sum(r['ok'] for r in sel)}/{len(sel)} |")
    roots = [r for r in rows if r.get("kind") == "root-only"]
    if roots:
        print()
        print("| Input | Leaf module | Page | Mode | Root-only rebuild wall s | user s | RSS GiB | OK |")
        print("|---|---|---|---|---|---|---|---|")
        rk = []
        for r in roots:
            k = (r["input"], r["leaf_bytes"], r["page_size"], r["mode"])
            if k not in rk:
                rk.append(k)
        for k in rk:
            sel = [r for r in roots if (r["input"], r["leaf_bytes"], r["page_size"], r["mode"]) == k]
            print(f"| {k[0]} | {k[1] // 1024} KiB | {k[2]} | {k[3]} | {fmt([r['wall_s'] for r in sel])} | "
                  f"{fmt([r['user_s'] for r in sel])} | {gib(max(r['max_rss_kib'] for r in sel))} | "
                  f"{sum(r['ok'] for r in sel)}/{len(sel)} |")
    base = [r for r in rows if r.get("kind") == "baseline"]
    if base:
        print()
        print("| Input | Baseline | lean -j | Wall s | user s | RSS GiB | OK |")
        print("|---|---|---|---|---|---|---|")
        bk = []
        for r in base:
            k = (r["input"], r["threads"])
            if k not in bk:
                bk.append(k)
        for k in bk:
            sel = [r for r in base if (r["input"], r["threads"]) == k]
            print(f"| {k[0]} | `blake3_pages_def` | {k[1]} | {fmt([r['wall_s'] for r in sel])} | "
                  f"{fmt([r['user_s'] for r in sel])} | {gib(max(r['max_rss_kib'] for r in sel))} | "
                  f"{sum(r['ok'] for r in sel)}/{len(sel)} |")
    hdd = [r for r in rows if r.get("kind") == "hdd-store"]
    if hdd:
        print()
        print("| Input | HDD store (prerequisite of the bridge) | Page | Modules | Generate s | Build wall s | Proc RSS GiB |")
        print("|---|---|---|---|---|---|---|")
        for r in hdd:
            print(f"| {r['input']} | `lean_hdd.py`, {r['leaf_bytes'] // 1024} KiB leaves | {r['page_size']} | "
                  f"{r['modules']} | {r['generate_wall_s']:.2f} | {r['build_wall_s']:.2f} | "
                  f"{gib(r['max_proc_rss_kib'])} |")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
