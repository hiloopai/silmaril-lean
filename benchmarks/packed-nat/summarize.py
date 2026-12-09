#!/usr/bin/env python3
"""Markdown tables from the raw samples of `bench.py --raw`.

Every cell is the median over all samples (runs x reps) of one case at one width, minus the
median of the `control` row at that width (the fixed cost of one `addDecl`), in microseconds.
Usage: python3 -I benchmarks/packed-nat/summarize.py raw.tsv > tables.md
"""
import statistics
import sys
from collections import defaultdict


def main():
    rows = defaultdict(list)
    widths = set()
    with open(sys.argv[1]) as f:
        next(f)
        for line in f:
            w, _run, case, us = line.rstrip("\n").split("\t")
            rows[(int(w), case)] += [float(x) / 1000 for x in us.split(",")]
            widths.add(int(w))
    widths = sorted(widths)
    ctrl = {w: statistics.median(rows[(w, "control")]) for w in widths}

    def net(w, case):
        xs = rows.get((w, case))
        if not xs:
            return None
        return (statistics.median(xs) - ctrl[w]) * 1000

    cases = sorted({c for (_, c) in rows})
    groups = defaultdict(list)
    for c in cases:
        groups[c.split("/")[0]].append(c)
    print("| width (bits) | " + " | ".join(str(w) for w in widths) + " |")
    print("|---|" + "---:|" * len(widths))
    print("| control (µs, absolute) | " + " | ".join(f"{ctrl[w] * 1000:.0f}" for w in widths) + " |")
    print("| samples per cell | " + " | ".join(str(len(rows[(w, 'control')])) for w in widths) + " |")
    for g, cs in groups.items():
        if g == "control":
            continue
        print(f"| **{g}** |" + " |" * len(widths))
        for c in cs:
            cells = []
            for w in widths:
                v = net(w, c)
                cells.append("–" if v is None else f"{v:.0f}")
            label = c.split("/", 1)[1] if "/" in c else c
            print(f"| {label} | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()
