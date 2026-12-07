#!/usr/bin/env python3
"""Compare an unnamed `SUFFICES ASSUME NEW x \\in S, NEW y \\in T PROVE P` with pinned tlapm.

`ProofFrontEnd.prepare` reads an unnamed `SUFFICES ASSUME NEW x₁ \\in S₁, …, NEW xₖ \\in Sₖ PROVE P`
with `k ≥ 2` bounded `NEW` constants and no other assumption (`telescopeSteps` and the guards
after it in `Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean`). This script writes mirrors
of such proofs, runs the pinned tlapm with `-N --printallobs` (no backend is called) and compares,
for every leaf, its visible facts and which of `x` and `y` are declared there, with which domain
and in which order. It then runs the backends for the verdicts, and checks the sources tlapm
rejects. It does not extrapolate from the one-`NEW` step:

* in the step's proof, and in the blocks nested in it, the sequent
  `ASSUME NEW CONSTANT x \\in D, NEW CONSTANT y \\in F(x) PROVE P` (the client's
  `\\A x \\in D : \\A y \\in F(x) : P`, `FactRef.sufficient`) is visible uncited and `ONLY` drops it;
  neither `x` nor `y` is declared there, and naming either is an error;
* in the rest of the block, and in the blocks nested in it, `x` and then `y` are declared, as
  `NEW CONSTANT x \\in D` and `NEW CONSTANT y \\in F(x)`: the later domain mentions the earlier
  constant, and `ONLY` keeps both (the client's declaration domains, in source order);
* after the enclosing block neither is found, and a domain cannot mention a later `NEW`.

tlapm also accepts two `NEW`s of one name, a `NEW` of a name already declared and a `P` that
rebinds a `NEW` (it renames the inner one, as `x_1`). The client refuses each of them
(`conflictingName`). It also refuses to certify the declarations in the other order, which the
backends prove from the swapped sequent: the exact checker does not reorder quantifiers. Neither
refusal certifies anything tlapm would not.

The mirror's goal `x \\in E` needs the cited assumption `Sub`, so the verdicts discriminate; the
Lean examples use the goals the exact checker can match.

Usage: python3 -I tests/semantics/tla-suffices-new-telescope/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent

HEADER = r"""---- MODULE {name} ----
CONSTANT C, D, E, F(_)
Dom == D
ASSUME A == C = 1
ASSUME Sub == \A z \in D : z \in E
"""

# The header has 5 lines, so the theorem is on line 6 and the proof starts on line 7.
BASE = r"""THEOREM T == \A x \in D : \A y \in F(x) : x \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in F(x) PROVE x \in E
  OBVIOUS
<1> QED BY ONLY Sub
"""

THEOREM = "THEOREM T == \\A x \\in D : \\A y \\in F(x) : x \\in E\n"
STEP = "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x) PROVE x \\in E\n"
JUSTIFICATION = "  OBVIOUS\n"
QED = "<1> QED BY ONLY Sub\n"
X = r"NEW CONSTANT x \in D"
Y = r"NEW CONSTANT y \in F(x)"

# (name, edits, client reading, {source line: (expected visible facts, declarations in order)}).
# `GEN` is the step's unnamed sequent (tlapm's `<1>_aN`).
CASES = [
    ("Base", [], "certified (TelescopeSteps.Dependent)", {
        8: (["GEN"], []),
        9: (["Sub"], [X, Y]),
    }),
    ("UncitedJustification", [(JUSTIFICATION, "  BY A\n")],
     "the sequent is visible uncited, beside a citation", {
        8: (["GEN", "A"], []),
    }),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")],
     "ONLY drops the sequent: not certified (TelescopeSteps.OnlyJustification)", {
        8: (["A"], []),
    }),
    ("NestedJustification",
     [(JUSTIFICATION, "  <2>1. \\A u \\in D : \\A v \\in F(u) : u \\in E\n    OBVIOUS\n"
                      "  <2> QED BY ONLY <2>1\n")],
     "the nested leaves see the sequent, and no declaration (TelescopeSteps.NestedJustification)", {
        9: (["GEN"], []),
        10: (["<2>1"], []),
    }),
    ("OnlyContinuation", [(QED, "<1> USE A\n<1> QED BY ONLY Sub\n")],
     "ONLY keeps both domains, in order (TelescopeSteps.OnlyDomains)", {
        10: (["Sub"], [X, Y]),
    }),
    ("UncitedContinuation", [(QED, "<1> USE A\n<1> QED BY Sub\n")],
     "the USEd fact joins the two domains", {
        10: (["Sub", "A"], [X, Y]),
    }),
    ("NestedContinuation",
     [(QED, "<1>1. x \\in E\n  <2>1. y \\in F(x)\n    BY ONLY A\n  <2> QED BY ONLY Sub\n"
            "<1> QED BY ONLY <1>1\n")],
     "both declarations reach the nested block, under ONLY (TelescopeSteps.NestedContinuation)", {
        11: (["A"], [X, Y]),
        12: (["Sub"], [X, Y]),
        13: (["<1>1"], [X, Y]),
    }),
]

# Backend verdicts: (name, edits, line or None for every obligation, proved).
VERDICTS = [
    ("Base", [], None, True),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")], 8, False),
    # The later domain is usable in the rest of the block under ONLY, at the earlier constant.
    ("LaterDomain", [(QED, "<1>1. y \\in F(x)\n  BY ONLY A\n<1> QED BY ONLY Sub\n")], 10, True),
    ("EarlierDomain", [(QED, "<1>1. x \\in D\n  BY ONLY A\n<1> QED BY ONLY Sub\n")], 10, True),
    # Without `Sub` the domains do not prove `x \in E`.
    ("DomainsOnly", [(QED, "<1> QED BY ONLY A\n")], 9, False),
    # Three `NEW`s, each domain mentioning the one before.
    ("Three", [(THEOREM + STEP,
                "THEOREM T == \\A x \\in D : \\A y \\in F(x) : \\A z \\in F(y) : x \\in E\n"
                "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x), NEW z \\in F(y) PROVE x \\in E\n")],
     None, True),
    # The backends prove the swapped sequent too; the exact checker does not reorder
    # (TelescopeSteps.Swapped is not certified).
    ("Swapped", [(THEOREM + STEP,
                  "THEOREM T == \\A x \\in D : \\A y \\in E : x \\in E\n"
                  "<1> SUFFICES ASSUME NEW y \\in E, NEW x \\in D PROVE x \\in E\n")], 8, True),
]

# Sources tlapm rejects, with its message, and what the client does.
REJECTED = [
    ("XInJustification", [(JUSTIFICATION, "  BY A, x \\in D\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("YInJustification", [(JUSTIFICATION, "  BY A, y = y\n")],
     'Operator "y" not found', "refused: unknownName y"),
    ("Forward", [(STEP, "<1> SUFFICES ASSUME NEW y \\in F(x), NEW x \\in D PROVE x \\in E\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("YAfterBlock", [(STEP + JUSTIFICATION + QED,
                      "<1>1. \\A x \\in D : \\A y \\in F(x) : x \\in E\n"
                      "  <2> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x) PROVE x \\in E\n"
                      "    OBVIOUS\n  <2> QED BY ONLY Sub\n<1>2. y = y\n  OBVIOUS\n"
                      "<1> QED BY ONLY <1>1\n")],
     'Operator "y" not found', "refused: unknownName y"),
    ("YInLaterTheorem", [(QED, QED + "THEOREM U == y = y\n")],
     'Operator "y" not found', "refused: unknownName y"),
]

# Sources tlapm accepts and the client refuses (`conflictingName`), with the name tlapm gives the
# shadowing binder in its obligations.
SHADOWED = [
    ("Duplicate", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW x \\in D PROVE x \\in E\n")],
     "x_1"),
    ("DeclaredName", [(THEOREM + STEP,
                       "THEOREM T == \\A x \\in D : \\A y \\in F(x) : x \\in E\n"
                       "<1> SUFFICES ASSUME NEW x \\in D, NEW C \\in F(x) PROVE x \\in E\n")],
     "C_1"),
    ("RebindingBody", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x) PROVE "
                              "\\E y \\in D : x \\in E\n")],
     "y_1"),
]


def source(name, edits):
    proof = BASE
    for old, new in edits:
        if proof.count(old) != 1:
            raise RuntimeError(f"{name}: expected one occurrence of {old!r}")
        proof = proof.replace(old, new)
    return HEADER.format(name=name) + proof + "====\n"


def main_entry(have, found, line):
    """The leaf's own obligation on `line`: not the sub-obligation of one of its citations."""
    main = [entry for entry in found.values()
            if entry["line"] == line and entry["text"] is not None
            and not re.fullmatch(r"<\d+>\w+|[A-Z]\w*", have["facts"](entry["text"])[1].strip())]
    if len(main) != 1:
        raise RuntimeError(f"expected one leaf obligation on line {line}, found {len(main)}")
    return main[0]["text"]


def declarations(printed):
    """The bounded `NEW CONSTANT x`/`y` declarations of a printed obligation, in order."""
    flat = " ".join(printed.split())
    found = [(flat.index(item), item) for item in (X, Y) if item in flat]
    if re.search(r"NEW CONSTANT [xy]_\d", flat):
        raise RuntimeError(f"a renamed declaration:\n{printed}")
    return [item for _, item in sorted(found)]


def run(tlapm, work, name):
    return subprocess.run(
        [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-N", "--printallobs",
         f"{name}.tla"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=600).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tlapm-binary", type=Path,
                        help="an installed tlapm built from an accepted commit, instead of downloading it")
    parser.add_argument("--tlapm-archive", type=Path,
                        help="a local copy of an accepted TLAPS archive, instead of downloading it")
    args = parser.parse_args()
    theorems = runpy.run_path(str(HERE.parent / "tla-instance-theorems" / "check.py"))
    have = runpy.run_path(str(HERE.parent / "tla-have-scope" / "check.py"))
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        if args.tlapm_binary:
            tlapm = theorems["tlapm_version"](args.tlapm_binary)
        else:
            tlapm = theorems["install_tlapm"](None, work, args.tlapm_archive)
        for name, edits, client, expected in CASES:
            text = source(name, edits)
            (work / f"{name}.tla").write_text(text)
            found = have["obligations"](tlapm, work, name, prove=False)
            for line, (want, declared) in expected.items():
                printed = main_entry(have, found, line)
                got = have["facts"](printed)[0]
                if Counter(got) != Counter(want):
                    raise RuntimeError(f"{name}, line {line} ({text.splitlines()[line - 1].strip()}): "
                                       f"tlapm uses {got}, expected {want}")
                if declarations(printed) != declared:
                    raise RuntimeError(f"{name}, line {line}: declarations "
                                       f"{declarations(printed)}, expected {declared}:\n{printed}")
            print(f"{name}: tlapm's visible facts and declarations match ({client})", flush=True)
        for name, edits, line, proved in VERDICTS:
            (work / f"{name}.tla").write_text(source(name, edits))
            found = have["obligations"](tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            message = "proves every obligation" if proved else "does not prove the leaf"
            print(f"{name}{'' if line is None else f', line {line}'}: tlapm {message}", flush=True)
        for name, edits, error, client in REJECTED:
            (work / f"{name}.tla").write_text(source(name, edits))
            output = run(tlapm, work, name)
            if error not in output:
                raise RuntimeError(f"{name}: tlapm did not report {error!r}:\n{output}")
            print(f"{name}: tlapm rejects the source ({client})", flush=True)
        for name, edits, renamed in SHADOWED:
            (work / f"{name}.tla").write_text(source(name, edits))
            output = run(tlapm, work, name)
            if "@!!type:error" in output or "rror" in output or "@!!count:" not in output:
                raise RuntimeError(f"{name}: tlapm did not accept the source:\n{output}")
            if not re.search(rf"\b{renamed}\b", output):
                raise RuntimeError(f"{name}: tlapm did not rename the binder to {renamed}:\n{output}")
            print(f"{name}: tlapm accepts and renames the binder {renamed}; the client refuses "
                  "(conflictingName)", flush=True)
    total = len(CASES) + len(VERDICTS) + len(REJECTED) + len(SHADOWED)
    print(f"Pinned tlapm agrees on {total} sources", flush=True)


if __name__ == "__main__":
    main()
