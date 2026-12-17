"""Require the complete, injective SSA-v2 comparison at 2cf150ea."""

import argparse
from hashlib import sha256
from pathlib import Path

OCCURRENCES = "2efe45782d5ca243c780eed431e1f417f48ed0c4115dcb5c9014cd5e3370b788"
DEPENDENCIES = "c6bc60d7be2a044fd9ca474436c916418b8b0524f8744a2cda5f472e02ba3d2a"
EQUAL = {"same", "defeq"}


def rows(path):
    with path.open(encoding="utf-8") as data:
        for line in data:
            yield tuple(line.rstrip("\n").split("\t"))


def fingerprint(lines):
    return sha256("".join(sorted(lines)).encode()).hexdigest()


def check(report_path, dependencies_path):
    report = list(rows(report_path))
    locs = ("\t".join(row[:3]) + "\n" for row in report)
    if fingerprint(locs) != OCCURRENCES:
        raise ValueError("Source declarations or locations changed")
    targets, definitions, parsers = {}, set(), set()
    for _, _, name, mod, dst, sig, val in report:
        if not mod.startswith("Silmaril.SSA.") or sig not in EQUAL:
            raise ValueError(f"{name} does not match a public declaration ({sig})")
        if targets.setdefault(name, dst) != dst:
            raise ValueError(f"Ambiguous mapping for {name}")
        if val == "-":
            continue
        definitions.add(name)
        if val == "parser":
            parsers.add(name)
        elif val not in EQUAL:
            raise ValueError(f"Definition mismatch at {name} ({val})")
    if len(targets) != 20301 or len(set(targets.values())) != len(targets):
        raise ValueError("A public name is missing or reused")
    if len(definitions) != 3211 or parsers != {"SSA.SC.Std.tacticLg_simp_"}:
        raise ValueError("Incomplete definition comparison or unexpected parser translation")

    # Include generated constants on dependency paths and the constructors
    # of each inductive, even when the inductive's own type is unchanged.
    names, edges = set(), []
    for name, *refs in rows(dependencies_path):
        names.add(name)
        edges.append("\t".join([name, *sorted(set(refs))]) + "\n")
    if len(names) != 36052 or targets.keys() - names:
        raise ValueError("Incomplete source dependency graph")
    if fingerprint(edges) != DEPENDENCIES:
        raise ValueError("Source dependency edges changed")
    print(f"{len(report)} occurrences, {len(targets)} public names, "
          f"{len(definitions)} definition values, no mismatches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("dependencies", type=Path)
    args = parser.parse_args()
    check(args.report, args.dependencies)
