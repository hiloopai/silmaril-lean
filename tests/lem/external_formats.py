#!/usr/bin/env python3
"""Compare format and sort probes with pinned Lem, then audit the original library."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment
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


def replay(work, src, lean, env):
    batches, _, emitted = closures(work, src)
    names = [b[0] for b in batches if b[0] in emitted]
    rows = run(*lean, src, *names, env=env, text=True).splitlines()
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, args.repository.resolve() if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Linker.External.Tests")
        env = driver_environment(work, coverage=True)
        lean = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
                *compiled_standard(work), "--run", HERE / "directives/External.lean"]
        probes(work, src, lean, env)
        replay(work, src, lean, env)
