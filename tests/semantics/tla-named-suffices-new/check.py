#!/usr/bin/env python3
"""Compare a named `<n>l. SUFFICES ASSUME NEW x \\in S PROVE P` with pinned tlapm.

`ProofFrontEnd.prepare` reads a named `SUFFICES ASSUME NEW x \\in D PROVE P` with one bounded
`NEW` and no other assumption (`namedNewSteps` and the guards after it in
`Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean`). This script writes mirrors of such
proofs, runs the pinned tlapm with `-N --printallobs` (no backend is called) and compares, for
every leaf, its visible facts and whether `x` is declared there with its domain. It then runs the
backends, whose printed obligations expand the label, and checks the verdicts and what `<1>s`
denotes on each side of the step. It does not extrapolate from the formula-assumption steps:

* in the step's proof, and in the blocks nested in it, `<1>s` is the sequent
  `ASSUME NEW CONSTANT x \\in D PROVE P` (the client's `\\A x \\in D : P`, `FactRef.sufficient`),
  visible uncited; `ONLY` drops it unless `<1>s` is cited; `x` is not declared;
* in the rest of the block, and in the blocks nested in it, `x` is declared as
  `NEW CONSTANT x \\in D`, which `ONLY` keeps (the client's declaration domain), and `<1>s` is
  `TRUE`, the conjunction of no ordinary assumptions. The client refuses the name there
  (`vacuousStepCitation`) instead of reading it as the domain;
* after the enclosing block neither `x` nor `<2>s` is found.

`HIDE <1>s` is rejected by tlapm on both sides unless a `USE` came first; the client refuses
`HIDE <1>s` in the step's proof in every case. tlapm also accepts a reused label (it renames the
later step `<1>s_1`); the client keeps refusing it (`duplicateStepLabel`). Neither refusal
certifies anything tlapm would not.

The mirror's goal `\\A x \\in D : x \\in E` needs the cited assumption `Sub`, so the verdicts
discriminate; the Lean examples use the goals the exact checker can match.

Usage: python3 -I tests/semantics/tla-named-suffices-new/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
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
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
ASSUME Sub == \A z \in D : z \in E
THEOREM T == \A x \in D : x \in E
"""

# The header has 6 lines, so the proof starts on line 7.
CITED = r"""<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in E
  BY ONLY <1>s
<1> QED BY ONLY Sub
"""

STEP = "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in E\n"
JUSTIFICATION = "  BY ONLY <1>s\n"
QED = "<1> QED BY ONLY Sub\n"
DECLARED = r"NEW CONSTANT x \in D"
SEQUENT = r"ASSUME NEW CONSTANT x \in D PROVE x \in E"

# (name, edits, client reading, {source line: (expected visible facts, x declared)}).
CASES = [
    ("Cited", [], "certified (Cited)", {
        8: (["<1>s"], False),
        9: (["Sub"], True),
    }),
    ("Uncited", [(JUSTIFICATION, "  BY A\n"), (QED, "<1> QED BY Sub\n")],
     "the sequent is visible uncited (Uncited)", {
        8: (["<1>s", "A"], False),
        9: (["Sub"], True),
    }),
    ("OnlyUncited", [(JUSTIFICATION, "  BY ONLY A\n")], "not certified (OnlyUncited)", {
        8: (["A"], False),
    }),
    ("NestedJustification",
     [(JUSTIFICATION, "  <2>1. \\A y \\in D : y \\in E\n    BY ONLY <1>s\n"
                      "  <2>2. \\A y \\in D : y \\in E\n    BY A\n"
                      "  <2> QED BY ONLY <2>1\n")],
     "the nested leaves see the sequent, cited or not (NestedJustification)", {
        9: (["<1>s"], False),
        11: (["<1>s", "A"], False),
    }),
    ("UsedJustification", [(JUSTIFICATION, "  <2> USE <1>s\n  <2> QED BY A\n")],
     "USE adds a copy of a fact already visible; the client's set is the same", {
        9: (["<1>s", "<1>s", "A"], False),
    }),
    ("UsedHiddenJustification",
     [(JUSTIFICATION, "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY A\n")],
     "tlapm hides the sequent; the client refuses the HIDE (unsupportedCitation)", {
        10: (["A"], False),
    }),
    ("CitedContinuation", [(QED, "<1> QED BY ONLY <1>s, Sub\n")],
     "<1>s is TRUE here; the client refuses it (vacuousStepCitation)", {
        9: (["<1>s", "Sub"], True),
    }),
    ("UsedContinuation", [(QED, "<1> USE <1>s\n<1> QED BY Sub\n")],
     "refused (vacuousStepCitation)", {
        10: (["<1>s", "Sub"], True),
    }),
    ("NestedContinuation",
     [(QED, "<1>1. x \\in E\n  <2>1. x \\in E\n    BY ONLY Sub\n  <2> QED BY ONLY <2>1\n"
            "<1> QED BY ONLY <1>1\n")],
     "x and its domain reach the nested block, under ONLY (NestedContinuation)", {
        11: (["Sub"], True),
        12: (["<2>1"], True),
        13: (["<1>1"], True),
    }),
]

# Backend verdicts, and what `<1>s` expands to in the leaf's printed obligation.
# (name, edits, line or None for every obligation, proved, expansion of `<1>s` among the facts)
VERDICTS = [
    ("Cited", [], None, True, None),
    ("CitedJustification", [], 8, True, SEQUENT),
    # The sequent alone proves the current goal; without it the justification fails.
    ("UncitedJustification", [(JUSTIFICATION, "  BY A\n")], 8, True, None),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")], 8, False, None),
    # After the step `<1>s` is `TRUE`: it does not prove `x \in E`, and the domain, which ONLY
    # keeps, proves it with `Sub`.
    ("ContinuationTrue", [(QED, "<1> QED BY ONLY <1>s, Sub\n")], 9, True, "TRUE"),
    ("ContinuationNotGoal", [(QED, "<1>1. x \\in E\n  BY ONLY <1>s\n<1> QED BY ONLY <1>1\n")],
     10, False, "TRUE"),
    ("ContinuationDomain", [(QED, "<1>1. x \\in D\n  BY ONLY A\n<1> QED BY ONLY <1>1, Sub\n")],
     10, True, None),
]

# Sources tlapm rejects, with its message, and what the client does.
REJECTED = [
    ("XInJustification", [(JUSTIFICATION, "  BY ONLY <1>s, x \\in D\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("XAfterBlock", [(STEP + JUSTIFICATION + QED,
                      "<1>1. \\A x \\in D : x \\in E\n"
                      "  <2>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in E\n    BY ONLY <2>s\n"
                      "  <2> QED BY ONLY Sub\n<1>2. x \\in E\n  BY Sub\n<1> QED BY ONLY <1>1\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("LabelAfterBlock", [(STEP + JUSTIFICATION + QED,
                          "<1>1. \\A x \\in D : x \\in E\n"
                          "  <2>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in E\n    BY ONLY <2>s\n"
                          "  <2> QED BY ONLY Sub\n<1> QED BY ONLY <1>1, <2>s\n")],
     'Operator "<2>s" not found', "refused: stepNotInScope <2>s"),
    ("HiddenJustification", [(JUSTIFICATION, "  <2> HIDE <1>s\n  <2> QED BY A\n")],
     "cannot be hidden", "refused: unsupportedCitation"),
    ("HiddenContinuation", [(QED, "<1> HIDE <1>s\n<1> QED BY Sub\n")],
     "cannot be hidden", "refused: vacuousStepCitation"),
]


def source(name, edits):
    proof = CITED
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
    scope = runpy.run_path(str(HERE.parent / "tla-sequent-scope" / "check.py"))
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
                if (DECLARED in " ".join(printed.split())) != declared:
                    raise RuntimeError(f"{name}, line {line}: x is "
                                       f"{'not ' if declared else ''}declared:\n{printed}")
            print(f"{name}: tlapm's visible facts and declarations match ({client})", flush=True)
        for name, edits, line, proved, expansion in VERDICTS:
            (work / f"{name}.tla").write_text(source(name, edits))
            found = have["obligations"](tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            message = "proves every obligation" if proved else "does not prove the leaf"
            if expansion is not None:
                for facts in scope["leaf_facts"](tlapm, work, name, line):
                    if expansion not in facts:
                        raise RuntimeError(f"{name}, line {line}: <1>s is not {expansion} in {facts}")
                    other = "TRUE" if expansion == SEQUENT else SEQUENT
                    if other in facts:
                        raise RuntimeError(f"{name}, line {line}: {other} is a fact in {facts}")
                message += f"; <1>s is {expansion}"
            print(f"{name}{'' if line is None else f', line {line}'}: tlapm {message}", flush=True)
        for name, edits, error, client in REJECTED:
            (work / f"{name}.tla").write_text(source(name, edits))
            output = subprocess.run(
                [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-N", f"{name}.tla"],
                cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=600).stdout
            if error not in output:
                raise RuntimeError(f"{name}: tlapm did not report {error!r}:\n{output}")
            print(f"{name}: tlapm rejects the source ({client})", flush=True)
    print(f"Pinned tlapm agrees on {len(CASES) + len(VERDICTS) + len(REJECTED)} sources", flush=True)


if __name__ == "__main__":
    main()
