#!/usr/bin/env python3
"""Compare format and sort probes with pinned Lem, then audit the original library."""

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment, reference
from cross_library import closures

TERM = '''val first : bool -> bool -> bool
let first x y = x
declare hol target_rep function first x y = special '''
SORT = "type box 'a 'b 'c = Box of 'a * 'b * 'c\ndeclare isabelle target_sorts box = "
CASES = [
    (TERM + '''"SND (%e,%e)" y x
declare isabelle target_rep function first x y = special "snd (%e,%e)" y x
let call a b = first a b
assert p : call true false''', True),
    (SORT + '''_ `linorder`
val keep : forall 'a 'b 'c. box 'a 'b 'c -> box 'a 'b 'c
let keep x = x''', True),
    (TERM + '"%e%e" x x', True),
    (TERM + '"literal"', True),
    (TERM + '"%e" (if x then y else x)', True),
    (TERM + '"%e" (x y)', False),
    (TERM + '"%e" missing\nlet missing = true', False),
    (TERM + '"%e%e" x', False),
    (TERM + '""', False),
    (SORT + "_ _ _ _", False),
    (SORT + "_\ndeclare isabelle target_sorts box = `linorder`", False),
]


def probes(work, src, lean, env):
    paths = []
    for i, (text, expected) in enumerate(CASES):
        path = work / f"case{i}.lem"
        path.write_text(text + "\n")
        paths.append(path)
        result = subprocess.run([src / "bin/lem", "-lib", src / "library", "-hol", "-isa", path],
                                cwd=work, capture_output=True, text=True)
        if (result.returncode == 0) != expected:
            raise SystemExit(f"unexpected Lem result for {path.name}\n{result.stderr}")
    for f, expected in [("case0Script.sml", "SND (b,a)"), ("Case0.thy", "snd (b,a)"),
                        ("Case1.thy", "('a,('b::linorder),'c)box")]:
        if expected not in (work / f).read_text():
            raise SystemExit(f"expected {expected!r} in {f}")
    results = run(*lean, "--probe", *paths, env=env, text=True).splitlines()
    if results != [str(expected).lower() for _, expected in CASES]:
        raise SystemExit(f"unexpected Lean results {results}")
    print(f"{len(paths)} selection probes and three emitted fragments passed.")


def check_inventory(rows, output):
    # The driver compares entire located declarations in each file
    # against the parsed selection. Guard the size of the demand too.
    seen = Counter()
    for row in rows:
        target, path, line, kind, covered = row.split("\t")
        if kind == "type" and path == "library/machine_word.lem":
            kind = "word"
        if covered != "true":
            raise SystemExit(f"no {kind} evidence at {path}:{line} for {target}")
        seen[target, kind] += 1
    counts = {
        "hol": dict(admin=147, word=314, type=17, quotation=175, replacement=61, operator=85,
                    imports=17, deferred=8, format=2, unavailable=5),
        "isabelle": dict(admin=102, word=314, type=15, quotation=146, replacement=58, operator=117,
                         imports=9, deferred=8, sorts=2, unavailable=5),
    }
    if seen != {(t, k): n for t, kinds in counts.items() for k, n in kinds.items()}:
        raise SystemExit(f"different library demand {seen}")
    if output:
        output.write_text("\n".join(rows) + "\n", encoding="utf-8")
    for target, kinds in counts.items():
        print(f"{target} selected directives, imports and deferred inlines checked: {sum(kinds.values())}.")


def replay(work, src, lean, env, inventory):
    batches, _, emitted = closures(work, src)
    names = [b[0] for b in batches if b[0] in emitted]
    rows = run(*lean, src, *names, env=env, text=True).splitlines()
    check_inventory([row.split("\t", 1)[1] for row in rows if row.startswith("inventory\t")], inventory)
    rows = [row for row in rows if not row.startswith("inventory\t")]
    # Installation order in the unmodified union. Bool value jobs use
    # a separate library policy. Function includes inline and ASCII jobs.
    lines = {
        "hol": {
            "bool": [7, 21, 35, 41, 58, 64, 81, 87, 105, 112],
            "function": [7, 20, 28, 31, 43, 50, 51, 54, 56, 57, 58, 69],
            "machine_word": [1658],
            "map": [76],
        },
        "isabelle": {
            "bool": [7, 23, 35, 43, 58, 66, 81, 88, 105, 113],
            "function": [7, 19, 28, 42, 50, 51, 54, 56, 57, 58, 68],
            "machine_word": [14, 36],
        },
    }
    installations = [row for row in rows if row.startswith("whole\t")]
    if installations != [f"whole\t{t}\tlibrary/{module}.lem\t{n}" for t, cases in lines.items()
                         for module, ns in cases.items() for n in ns]:
        raise SystemExit("different Whole installation sites\n" + "\n".join(installations))
    print(f"{len(installations)} exact Whole installation checks passed.")
    rows = [row for row in rows if not row.startswith("whole\t")]
    expected = [
        "isabelle\tlibrary/machine_word.lem\t14\tMachine_word.mword\tsorts\tlen",
        "isabelle\tlibrary/machine_word.lem\t36\tMachine_word.itself\tsorts\tlen",
        "hol\tlibrary/machine_word.lem\t1658\tMachine_word.wordFromNumeral\t%ew\t0",
        "hol\tlibrary/map.lem\t76\tMap.insert\t%e |+ (%e, %e)\t2,0,1",
        "tex\tlibrary/num.lem\t70\tNum.**\t{%e}^{%e}\t0,1",
    ]
    if rows != [f"{t}\t{row}" for t in ("hol", "isabelle") for row in expected]:
        raise SystemExit("different original site readings\n" + "\n".join(rows))
    print("\n".join(rows))


def examples(src, lean, env, inventory):
    """Read the selected examples at their own cuts in reference-derived closures."""
    argv = [*lean[:-1], HERE / "directives/Examples.lean"]
    names = run("git", "ls-files", "library/*.lem", "examples/*.lem", cwd=src, text=True).splitlines()
    inputs = [n for n in names if n.startswith("examples/")]
    modules = {Path(n).stem[0].upper() + Path(n).stem[1:]: n for n in names}
    if len(names) != 42 or len(inputs) != 12 or len(modules) != len(names):
        raise SystemExit("unexpected original library and example roots")
    demand = run(*argv, "demand", src, *inputs, env=env, text=True).splitlines()
    roots = dict.fromkeys(tuple(row.split("\t")[:2]) for row in demand)
    rows = []
    for target, path in roots:
        ref, _ = reference(src, path, target)
        if not ref.get("emitted"):
            raise SystemExit(f"no reference output from {path} for {target}")
        files = [modules[m] for m in ref["modules"]]
        files.remove(path)
        rows.extend(run(*argv, target, src, path, *files, env=env, text=True).splitlines())
    if [r.rsplit("\t", 2)[0] for r in rows] != demand:
        raise SystemExit("example directives differ from the complete selected demand")
    counts = Counter()
    for row in rows:
        t, _, _, kind, ok = row.split("\t")
        if ok != "true":
            raise SystemExit(f"missing example directive {row}")
        counts[t, kind] += 1
    if counts != {("hol", "qualified"): 2, ("hol", "defined"): 2, ("hol", "type"): 3,
                  ("isabelle", "quotation"): 4, ("isabelle", "shift"): 3}:
        raise SystemExit(f"different example demand {counts}")
    if inventory:
        with inventory.open("a", encoding="utf-8") as f:
            f.write("\n".join(rows) + "\n")
    print(f"Matched {len(rows)} directives selected across {len(inputs)} original example roots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--inventory", type=Path, help="save selected directives, imports and deferred inline results as TSV")
    parser.add_argument("--examples", action="store_true", help="also audit the selected directives in all 12 example roots")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, args.repository.resolve() if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Linker.External.Tests",
            "+Silmaril.Logic.Lem.Directives.Linker.Whole.Tests",
            "+Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Tests",
            "+Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Tests")
        env = driver_environment(work, coverage=True)
        lean = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
                *compiled_standard(work), "--run", HERE / "directives/External.lean"]
        probes(work, src, lean, env)
        replay(work, src, lean, env, args.inventory)
        if args.examples:
            run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Cmm.Whole.Tests",
                "+Silmaril.Logic.Lem.Reconstruction.Whole.Standard", "+Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms")
            examples(src, lean, env, args.inventory)
