"""Verify the cumulative SSA-v2 edition through f590ad4c. Run from the project root."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import check
from history import HERE, git, history

sys.path.insert(0, str(HERE.parent / "split-transitions"))
import check_transitions as transitions
import compare
import inventory
import operators
from inventory import core, prior, require

PINNED = "Silmaril.SSA.KrishnaswamiF590ad4c.Thms"
CURRENT = "Silmaril.SSA.KrishnaswamiCurrent.Thms"
PROBE = "Silmaril.SSA.Krishnaswami4e6bef02.Thms"
FAMILIES = re.findall(r"^public import (\S+)$", inventory.path(PINNED).read_text(), re.M)
ORDERS = [[PINNED], [*reversed(FAMILIES), PINNED]]
GUIDE = prior.DOC / "krishnaswami-f590ad4c.md"
INVENTORY_SHA = "c48e444d2f05c2420260c1718ff01195b665c16d4fb687b0abac4cb59ab265f4"
JOBS = int(os.environ.get("JOBS", "1"))


def prepare(tmp):
    """Slice the released name layers at each change, including both heap revisions."""
    table, (old, new), bodies, steps = transitions.prepare(tmp)
    pins = list(history())
    base = len(prior.layers())
    require(len(old) == base + 10 and len(new) == len(old) + 3, "Changed edition layers")
    # Use all 28 original maps at the preceding pin. The later ports use
    # the equivalent per-command PE and forward-guard inventories.
    earlier = list(check.PINS)
    probe = ["names", "f103e7f4", "1eb1e67f",
             *earlier[earlier.index("93091d3d"):earlier.index(pins[0]) + 1]]
    require(len(probe) == 28 and probe[-1] == pins[0], "Changed probe inventory")
    operators.write_map(tmp / pins[0], [dict(prior.rows(HERE / (p + ".tsv"))) for p in probe])
    for i, pin in enumerate(pins[1:-1], 1):
        operators.write_map(tmp / pin, old[:base + i])
    operators.write_map(tmp / pins[-1], new)

    # Use the very same checked application traversal in both compilers.
    # The legacy commands and their fixed map counts remain untouched.
    text = (HERE / "Declarations.lean").read_text()
    mark = '  | "verify" :: path :: base :: roots =>'
    require(text.count(mark) == 1, "Unexpected cumulative command interface")
    mode = '''  | "paired" :: files :: names :: count :: path :: base :: roots =>
    verify true path [base] roots (files.toNat!, names.toNat!, count.toNat!)
'''
    (tmp / "Cumulative.lean").write_text(operators.cumulative(text.replace(mark, mode + mark)))
    return table, (old, new), bodies, steps


def inventories():
    path = HERE / "split-inventories.tsv"
    require(prior.digest(path.read_bytes()) == INVENTORY_SHA, "Changed compiler inventories")
    with path.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require([r["pin"] for r in rows] == list(history()), "Missing, repeated or reordered pin")
    for r in rows:
        helpers = int(r["helpers"])
        require(int(r["rules"]) == 228 and int(r["ranged"]) == int(r["names"]) + 8
                and int(r["distinct"]) == int(r["names"]) + 228 + helpers
                and int(r["total"]) == int(r["distinct"]) + 8, "Inconsistent counts at " + r["pin"])
    for row, key in zip(rows[-2:], ("previous", "current"), strict=True):
        require((row["dag"], row["report"]) == compare.HISTORY[key], "Changed split fingerprints")
    return {r["pin"]: r for r in rows}


def check_inputs(repo, directory, commit, modules):
    paths = ["lean/SSA", "lean/SSA.lean", "lean/lake-manifest.json", "lean/lakefile.toml",
             "lean/lean-toolchain"]
    blobs = {}
    for row in git(repo, "ls-tree", "-r", commit, "--", *paths):
        info, name = row.split("\t")
        if name in paths or name.endswith(".lean"):
            blobs[name] = info.split()[2]
    require(len(blobs) == modules + 3, "Missing Lean build inputs")
    actual = {"lean/" + p.relative_to(directory).as_posix() for p in (directory / "SSA").rglob("*.lean")}
    require(actual == set(blobs) - set(paths), "Unexpected source modules")
    inventory.verify_build(directory, blobs)
    manifest = json.loads((directory / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        pkg = directory / manifest["packagesDir"] / dep["name"]
        require(git(pkg, "rev-parse", "HEAD") == [dep["rev"]], "Different dependency " + dep["name"])
    prior.run("lake", "build", "SSA", cwd=directory)


def compile_audit(tmp, directory):
    """Build once under the compiler that will read these object files."""
    c = tmp / "closure.c"
    core.lean(tmp, "-c", c, HERE / "Closure.lean", cwd=directory, root=HERE)
    prior.run("lake", "env", "leanc", "-O2", "-o", tmp / "closure", c, cwd=directory)


def compare_pin(tmp, directory, row):
    p = row["pin"]
    audit = prior.run("lake", "env", tmp / "closure", "source-" + p, cwd=directory).decode()
    require(f'Audited {row["constants"]} constants ({row["theorems"]} theorems)' in audit,
            "Different source closure at " + p)
    print(p, audit, end="")
    data, deps = tmp / (p + ".jsonl"), tmp / (p + ".deps")
    for path, mode in ((data, "export-113"), (deps, "dependencies")):
        with path.open("wb") as stream:
            prior.run("lake", "env", tmp / "export", mode, output=stream, cwd=directory)
    require(prior.digest(data.read_bytes()) == row["dag"], "Different original DAG at " + p)
    expected = check.Inventory(int(row["names"]), int(row["definitions"]), int(row["graph"]),
                               row["locations"], row["dependencies"], 113, row["generated"])
    orders = ORDERS
    if p == "4e6bef02":
        require(expected == check.PINS[p], "Changed probe fingerprints")
        orders = [[PROBE], *orders]
    report = tmp / (p + ".result")
    size = [row[k] for k in ("modules", "distinct", "total")]
    for roots in orders:
        with report.open("wb") as stream:
            prior.run("lake", "env", tmp / "verify", "paired", *size, data, tmp / p, *roots,
                      output=stream)
        require(prior.digest(report.read_bytes()) == row["report"], "Changed comparison at " + p)
    check.check(report, deps, expected)
    print(f"{p}: {size[2]} occurrences matched in both orders.")


def source_checks(tmp, repo, dirs, inputs):
    commits, rows = history(repo), inventories()
    for p, directory in dirs.items():
        check_inputs(repo, directory, commits[p], int(rows[p]["modules"]))
    directory = next(iter(dirs.values()))
    compile_audit(tmp, directory)
    compare.executable(tmp, "export", directory)
    with ThreadPoolExecutor(JOBS) as pool:
        list(pool.map(lambda p: compare_pin(tmp, dirs[p], rows[p]), dirs))
    base, last = "3d458426", "f590ad4c"
    if last in dirs:
        inventory.source(repo, (dirs.get(base), dirs[last]), *inputs)
        for p in (base, last):
            if p in dirs:
                operators.constructors(tmp, dirs[p], ["SSA"])
                compare.original_clients(tmp, dirs[p], p == last)
        reference = compare.compare(tmp, ["SSA"], dirs[last])
        for order in ORDERS:
            require(compare.compare(tmp, order) == reference, "Different raw or paired stream")


# Dependency order matters for 'import all tests.ssa...'. Never use stale
# fixture oleans from the checkout. Each pass builds in a fresh directory.
CLIENTS = [*transitions.FIXTURES, *transitions.CLIENTS]
for topic, files in [
    ("cumulative", "Client Current LazyStart LiberalDiv MarkedMerge MarkedSteps Receipt UnifTrue"),
    ("forward-chain", "Takes"),
    ("forward-step", "Clients"),
    ("forward-heap", "Clients Return"),
    ("stage-invariant", "Cell Clients Join Opaque Probe"),
    ("fwd-env-rest", "Cases Fork Join"),
    ("forward-names", "Relations Stage StandIns Thread Witnesses"),
    ("split-transitions", "Constructors"),
]:
    CLIENTS.extend(HERE.parent / topic / (n + ".lean") for n in files.split())
CLIENTS = [p.resolve().relative_to(Path.cwd()) for p in CLIENTS]


def client_module(path):
    return ".".join(f"«{s}»" if "-" in s else s for s in path.with_suffix("").parts)


def clients(tmp, maps):
    require(len(CLIENTS) == len(set(CLIENTS)) == 42, "Changed client list")

    def compile_order(i, order):
        root = tmp / str(i)
        imports = "".join("import " + m + "\n" for m in order)
        for path in CLIENTS:
            src = root / path
            src.parent.mkdir(parents=True, exist_ok=True)
            text = path.read_text()
            if order:
                # Keep independent topics and fixture imports. No direct
                # author import may fill a hole in the cumulative exports.
                require(text.startswith("module\n"), f"Unexpected client: {path}")
                text = re.sub(r"^import Silmaril\.SSA\.Krishnaswami\S+\n", "", text, flags=re.M)
                text = "module\n" + imports + text.removeprefix("module\n")
            src.write_text(text)
            core.lean(root, "-o", src.with_suffix(".olean"), src)
        modules = [client_module(f) for f in CLIENTS]
        print(core.lean(root, "--run", HERE / "Closure.lean", "clients", *modules,
                        root=HERE).decode(), end="")

    with ThreadPoolExecutor(JOBS) as pool:
        list(pool.map(compile_order, range(3), [[], [CURRENT], ORDERS[1]]))
    # Check the public names of every retained, edited and retired command
    # and the hidden proof owners. Replay also compares both orders.
    checks = transitions.name_checks(maps)
    for order in ORDERS:
        text = "module\n" + "".join("import " + m + "\n" for m in order)
        (tmp / "Names.lean").write_text(text + checks)
        core.lean(tmp, tmp / "Names.lean")
    print(core.lean(tmp / "0", "--run", transitions.HERE / "Replay.lean", tmp / "owners",
                    *ORDERS[1], root=transitions.HERE).decode(), end="")
    blocks = re.findall(r"^```lean\n(.*?)^```$", GUIDE.read_text(), re.M | re.S)
    require(len(blocks) == 1, "Missing edition guide example")
    (tmp / "Guide.lean").write_text(blocks[0])
    core.lean(tmp, tmp / "Guide.lean")
    print("Checked the guide and 42 clients separately and in both cumulative orders.")


def public_checks(tmp, maps):
    inventories()
    require(re.findall(r"^public import (\S+)$", inventory.path(CURRENT).read_text(), re.M)
            == [PINNED], "Current must re-export the pinned edition")
    # Reassert each historical closure with its own root and original counts.
    compile_audit(tmp, ".")
    roots = ["joint"] + ["joint-" + p for p in check.PINS if (HERE / f"families-{p}.txt").exists()]
    require(len(roots) == 13, "Missing historical edition")
    roots.append("joint-f590ad4c")
    with ThreadPoolExecutor(JOBS) as pool:
        checks = pool.map(lambda root: prior.run("lake", "env", tmp / "closure", root), roots)
        for root, data in zip(roots, checks, strict=True):
            print(root, data.decode(), end="")
    for order in ORDERS:
        print(core.lean(tmp, "--run", HERE / "MergeOwners.lean", "split", *order,
                        root=HERE).decode(), end="")
        operators.constructors(tmp, ".", order)
        compare.compare(tmp, order)
    prior.run("lake", "env", "python3", "-B", HERE / "regression.py", tmp / "verify")
    clients(tmp, maps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", action="store_true", help="print the scoped make check targets")
    parser.add_argument("--source", type=Path, help="check original builds from this local Git store")
    parser.add_argument("--builds", type=Path, help="directory with <short-pin>/lean projects")
    parser.add_argument("--pin", choices=history(), help="check just this original revision")
    args = parser.parse_args()
    if args.targets:
        roots = {PINNED, CURRENT, PROBE}
        for client in CLIENTS:
            roots.update(re.findall(r"^import (Silmaril\.\S+)", client.read_text(), re.M))
        print(*("+" + m for m in sorted(roots)))
        return
    if (args.pin or args.builds) and not args.source:
        parser.error("--pin and --builds require --source")
    if args.source and not (args.builds or args.pin):
        parser.error("select --builds or --pin")
    with TemporaryDirectory() as name:
        tmp = Path(name)
        inputs = prepare(tmp)
        compare.executable(tmp, "verify", ".")
        if args.source:
            pins = [args.pin] if args.pin else history()
            dirs = {p: ((args.builds / p if args.builds else args.source) / "lean").resolve()
                    for p in pins}
            source_checks(tmp, args.source, dirs, inputs)
        else:
            public_checks(tmp, inputs[1])


if __name__ == "__main__":
    main()
