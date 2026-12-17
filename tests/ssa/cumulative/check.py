"""Reconcile a complete 2cf150ea kernel report with the published exceptions."""

import argparse
from collections import defaultdict, deque
from hashlib import sha256
from pathlib import Path

TABLES = Path(__file__).resolve().parents[3] / "docs/ssa/ssa-v2"
OCCURRENCES = "2efe45782d5ca243c780eed431e1f417f48ed0c4115dcb5c9014cd5e3370b788"
DEPENDENCIES = "c6bc60d7be2a044fd9ca474436c916418b8b0524f8744a2cda5f472e02ba3d2a"
EQUAL = {"same", "defeq"}


def rows(path):
    with path.open(encoding="utf-8") as data:
        for line in data:
            yield tuple(line.rstrip("\n").split("\t"))


def check_table(label, mismatches):
    path = TABLES / f"2cf150ea-{label}.tsv"
    expected = list(rows(path))[1:]
    if sorted(expected) != sorted(mismatches):
        added = sorted(set(mismatches) - set(expected))
        removed = sorted(set(expected) - set(mismatches))
        raise ValueError(f"{path.name} changed. New {added[:3]}, removed {removed[:3]}")


def check(report_path, dependencies_path):
    report = list(rows(report_path))
    locs = sorted("\t".join(row[:3]) + "\n" for row in report)
    if sha256("".join(locs).encode()).hexdigest() != OCCURRENCES:
        raise ValueError("Source declarations or locations changed")
    owners, types, values = {}, [], []
    for src, _, name, mod, dst, sig, val in report:
        if not mod.startswith("Silmaril.SSA.") or sig not in EQUAL | {"different", "untyped"}:
            raise ValueError(f"Unexpected declaration, visibility, kind or binder at {name}")
        if name in owners and owners[name][1] != dst:
            raise ValueError(f"Ambiguous mapping for {name}")
        owners[name] = (src, dst)
        if sig not in EQUAL:
            types.append((src, name, dst, sig))
        if val not in EQUAL | {"-"}:
            values.append((src, name, dst, val))
    if len(owners) != 20301 or len({dst for _, dst in owners.values()}) != len(owners):
        raise ValueError("A public name is missing or reused")
    if sum(r[-1] != "-" for r in report) != 3211:
        raise ValueError("Incomplete definition comparison")
    check_table("gaps", types)
    check_table("values", values)

    # Include generated constants on dependency paths. A constructor can
    # change a record even when the record itself still has the same type.
    reverse, names, edges = defaultdict(set), set(), []
    for name, *refs in rows(dependencies_path):
        names.add(name)
        edges.append("\t".join([name, *sorted(set(refs))]) + "\n")
        for ref in refs:
            reverse[ref].add(name)
    if len(names) != 36052 or owners.keys() - names:
        raise ValueError("Incomplete source dependency graph")
    if sha256("".join(sorted(edges)).encode()).hexdigest() != DEPENDENCIES:
        raise ValueError("Source dependency edges changed")
    direct = {name for _, name, _, state in types + values if state != "parser"}
    cause = {name: name for name in direct}
    queue = deque(sorted(direct))
    while queue:
        name = queue.popleft()
        for dependent in sorted(reverse[name] - cause.keys()):
            cause[dependent] = cause[name]
            queue.append(dependent)
    indirect = [(owners[n][0], n, cause[n]) for n in owners.keys() & (cause.keys() - direct)]
    check_table("dependent", indirect)
    print(f"{len(report)} occurrences, {len(owners)} distinct public names")
    print(f"{len(types)} type gaps, {len(direct)} distinct direct gaps, "
          f"{len(indirect)} additional dependents")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("dependencies", type=Path)
    args = parser.parse_args()
    check(args.report, args.dependencies)
