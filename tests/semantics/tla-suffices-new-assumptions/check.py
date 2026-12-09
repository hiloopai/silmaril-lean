#!/usr/bin/env python3
"""Compare an unnamed `SUFFICES ASSUME NEW x \\in S, H(x) PROVE F(x)` with pinned tlapm.

`ProofFrontEnd.prepare` reads an unnamed `SUFFICES ASSUME NEW x \\in S, H₁, …, Hₖ PROVE F` with one
bounded `NEW` constant followed by `k ≥ 1` ordinary formula assumptions (`assumingSteps` and the
guards after it in `Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean`). This script writes
mirrors of such proofs, runs the pinned tlapm with `-N --printallobs` (no backend is called) and
compares, for every leaf, its visible facts and whether `x` is declared there, with which domain.
It then runs the backends for the verdicts, and checks the sources tlapm rejects or accepts
beyond what the client models. It does not extrapolate from the one-`NEW` step or from the
step without `NEW`:

* in the step's proof, and in the blocks nested in it, the sequent
  `ASSUME NEW CONSTANT x \\in D, G(x) PROVE F(x)` (the client's `\\A x \\in D : G(x) => F(x)`,
  `FactRef.sufficient`) is visible uncited and `ONLY` drops it; `x` is not declared there, no
  assumption is a fact there, and naming `x` is an error;
* in the rest of the block, and in the blocks nested in it, `x` is declared as
  `NEW CONSTANT x \\in D`, kept by `ONLY` (the client's declaration domain), and each assumption
  is its own visible fact at `x`, in source order, dropped by `ONLY` (the client's
  `FactRef.component`, one per assumption);
* after the enclosing block, in a later sibling step or theorem, neither `x` nor an assumption
  is visible.

The backends prove the theorem's curried goal `\\A x \\in D : G(x) => (x \\in E => F(x))` from the
two-assumption sequent, the client's reading of it, and also the conjoined
`\\A x \\in D : G(x) /\\ x \\in E => F(x)`, which the exact checker does not certify: it does not
rewrite implications. tlapm also accepts a `NEW` of a name already declared and an assumption or
conclusion that rebinds `x` (it renames the inner binder, `C_1`, `x_1`), and an assumption
before the `NEW`; the client refuses the first two (`conflictingName`) and the last
(`unsupportedSuffices`: only the order `NEW`, then formulas, is modelled). No refusal certifies
anything tlapm would not.

The goal `F(x)` needs the assumption `G(x)` and the cited module assumption `Mono`, so the
verdicts discriminate: without either the continuation fails. The Lean examples use the goals the
exact checker can match.

Usage: python3 -I tests/semantics/tla-suffices-new-assumptions/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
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
CONSTANT C, D, E, F(_), G(_)
ASSUME A == C = 1
ASSUME Mono == \A z : G(z) => F(z)
"""

# The header has 4 lines, so the theorem is on line 5 and the proof starts on line 6.
BASE = r"""THEOREM T == \A x \in D : G(x) => F(x)
<1> SUFFICES ASSUME NEW x \in D, G(x) PROVE F(x)
  OBVIOUS
<1> QED BY Mono
"""

THEOREM = "THEOREM T == \\A x \\in D : G(x) => F(x)\n"
STEP = "<1> SUFFICES ASSUME NEW x \\in D, G(x) PROVE F(x)\n"
JUSTIFICATION = "  OBVIOUS\n"
QED = "<1> QED BY Mono\n"
X = r"NEW CONSTANT x \in D"
H = "G(x)"
SECOND = r"x \in E"
TWO = [(THEOREM + STEP,
        "THEOREM T == \\A x \\in D : G(x) => (x \\in E => F(x))\n"
        "<1> SUFFICES ASSUME NEW x \\in D, G(x), x \\in E PROVE F(x)\n")]
# The step in the proof of `<1>1`, then a sibling `<1>2` after the enclosing block.
SIBLING = (STEP + JUSTIFICATION + QED,
           "<1>1. \\A x \\in D : G(x) => F(x)\n"
           "  <2> SUFFICES ASSUME NEW x \\in D, G(x) PROVE F(x)\n"
           "    OBVIOUS\n  <2> QED BY Mono\n"
           "<1>2. C = 1\n  {sibling}\n<1> QED BY ONLY <1>1\n")

# (name, edits, client reading, {source line: (expected visible facts, declarations)}).
# `GEN` is the step's unnamed sequent (tlapm's `<1>_aN`). The assumptions among the visible facts
# must also appear in the expected order.
CASES = [
    ("Base", [], "certified (AssumingSteps.Needed): the sequent before, the assumption after", {
        7: (["GEN"], []),
        8: ([H, "Mono"], [X]),
    }),
    ("UncitedJustification", [(JUSTIFICATION, "  BY A\n")],
     "the sequent is visible uncited, beside a citation, and no assumption", {
        7: (["GEN", "A"], []),
    }),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")],
     "ONLY drops the sequent: not certified (AssumingSteps.OnlyJustification)", {
        7: (["A"], []),
    }),
    ("NestedJustification",
     [(JUSTIFICATION, "  <2>1. \\A u \\in D : G(u) => F(u)\n    OBVIOUS\n"
                      "  <2> QED BY ONLY <2>1\n")],
     "the nested leaves see the sequent, no assumption and no declaration "
     "(AssumingSteps.NestedJustification)", {
        8: (["GEN"], []),
        9: (["<2>1"], []),
    }),
    ("OnlyContinuation", [(QED, "<1> QED BY ONLY Mono\n")],
     "ONLY drops the assumption and keeps the domain (AssumingSteps.OnlyComponent)", {
        8: (["Mono"], [X]),
    }),
    ("UsedContinuation", [(QED, "<1> USE A\n<1> QED BY Mono\n")],
     "the USEd fact joins the assumption", {
        9: ([H, "A", "Mono"], [X]),
    }),
    ("UsedOnlyContinuation", [(QED, "<1> USE A\n<1> QED BY ONLY Mono\n")],
     "ONLY drops the USEd fact and the assumption, and keeps the domain", {
        9: (["Mono"], [X]),
    }),
    ("NestedContinuation",
     [(QED, "<1>1. F(x)\n  <2>1. G(x)\n    OBVIOUS\n  <2> QED BY Mono\n"
            "<1> QED BY ONLY <1>1\n")],
     "the assumption and the declaration reach the nested block "
     "(AssumingSteps.NestedContinuation)", {
        10: ([H], [X]),
        11: ([H, "Mono"], [X]),
        12: (["<1>1"], [X]),
    }),
    ("Two", TWO, "each assumption its own fact, in source order (AssumingSteps.Two)", {
        7: (["GEN"], []),
        8: ([H, SECOND, "Mono"], [X]),
    }),
    ("Sibling", [(SIBLING[0], SIBLING[1].format(sibling="BY A"))],
     "neither the assumption nor the declaration reaches a later sibling "
     "(AssumingSteps.InStep)", {
        8: (["GEN"], []),
        9: ([H, "Mono"], [X]),
        11: (["A"], []),
        12: (["<1>1"], []),
    }),
]

# Backend verdicts: (name, edits, line or None for every obligation, proved).
VERDICTS = [
    ("Base", [], None, True),
    # Without the assumption, or without `Mono`, the continuation fails.
    ("OnlyContinuation", [(QED, "<1> QED BY ONLY Mono\n")], 8, False),
    ("AssumptionOnly", [(QED, "<1> QED\n")], 8, False),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")], 7, False),
    # Omitting the assumption from the step: the justification still holds, but the
    # continuation cannot prove `F(x)` (AssumingSteps.Omitted).
    ("Omitted", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D PROVE F(x)\n")], 7, True),
    ("OmittedContinuation", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D PROVE F(x)\n")], 8, False),
    # Two assumptions: the curried theorem, the client's reading, is proved.
    ("Two", TWO, None, True),
    # The backends prove the conjoined goal too; the exact checker does not rewrite it
    # (AssumingSteps.Conjoined is not certified).
    ("Conjoined", [(THEOREM + STEP,
                    "THEOREM T == \\A x \\in D : G(x) /\\ x \\in E => F(x)\n"
                    "<1> SUFFICES ASSUME NEW x \\in D, G(x), x \\in E PROVE F(x)\n")], 7, True),
]

# Sources tlapm rejects, with its message, and what the client does.
REJECTED = [
    ("XInJustification", [(JUSTIFICATION, "  BY A, x \\in D\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("Forward", [(STEP, "<1> SUFFICES ASSUME G(x), NEW x \\in D PROVE F(x)\n")],
     'Operator "x" not found', "refused: unsupportedSuffices"),
    ("XAfterBlock", [(SIBLING[0], SIBLING[1].format(sibling="BY A")
                      .replace("<1>2. C = 1", "<1>2. G(x)"))],
     'Operator "x" not found', "refused: unknownName x"),
    ("XInLaterTheorem", [(QED, QED + "THEOREM U == G(x)\n")],
     'Operator "x" not found', "refused: unknownName x"),
]

# Sources tlapm accepts and the client refuses, with the name tlapm gives the shadowing binder
# in its obligations, or None when nothing is renamed.
REFUSED = [
    ("DeclaredName", [(STEP, "<1> SUFFICES ASSUME NEW C \\in D, G(C) PROVE F(C)\n")],
     "C_1", "conflictingName"),
    ("RebindingAssumption",
     [(THEOREM + STEP,
       "THEOREM T == \\A x \\in D : (\\E x \\in D : G(x)) => F(x)\n"
       "<1> SUFFICES ASSUME NEW x \\in D, \\E x \\in D : G(x) PROVE F(x)\n")],
     "x_1", "conflictingName"),
    ("RebindingConclusion",
     [(THEOREM + STEP + JUSTIFICATION + QED,
       "THEOREM T == \\A x \\in D : G(x) => \\E x \\in D : F(x)\n"
       "<1> SUFFICES ASSUME NEW x \\in D, G(x) PROVE \\E x \\in D : F(x)\n"
       "  OBVIOUS\n<1> QED OBVIOUS\n")],
     "x_1", "conflictingName"),
    ("AssumptionFirst",
     [(THEOREM + STEP,
       "THEOREM T == G(C) => \\A x \\in D : F(x)\n"
       "<1> SUFFICES ASSUME G(C), NEW x \\in D PROVE F(x)\n")],
     None, "unsupportedSuffices: only NEW, then formulas, is modelled"),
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
    """The bounded `NEW CONSTANT x` declarations of a printed obligation."""
    flat = " ".join(printed.split())
    if re.search(r"NEW CONSTANT [xC]_\d", flat):
        raise RuntimeError(f"a renamed declaration:\n{printed}")
    return [X] * flat.count(X)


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
    components = (H, SECOND)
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
                where = f"{name}, line {line} ({text.splitlines()[line - 1].strip()})"
                if Counter(got) != Counter(want):
                    raise RuntimeError(f"{where}: tlapm uses {got}, expected {want}")
                if [f for f in got if f in components] != [f for f in want if f in components]:
                    raise RuntimeError(f"{where}: assumptions in the order {got}, expected {want}")
                if declarations(printed) != declared:
                    raise RuntimeError(f"{where}: declarations {declarations(printed)}, "
                                       f"expected {declared}:\n{printed}")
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
        for name, edits, renamed, client in REFUSED:
            (work / f"{name}.tla").write_text(source(name, edits))
            output = run(tlapm, work, name)
            if "@!!type:error" in output or "rror" in output or "@!!count:" not in output:
                raise RuntimeError(f"{name}: tlapm did not accept the source:\n{output}")
            if renamed is not None and not re.search(rf"\b{renamed}\b", output):
                raise RuntimeError(f"{name}: tlapm did not rename the binder to {renamed}:\n{output}")
            note = f" and renames the binder {renamed}" if renamed else ""
            print(f"{name}: tlapm accepts{note}; the client refuses ({client})", flush=True)
    total = len(CASES) + len(VERDICTS) + len(REJECTED) + len(REFUSED)
    print(f"Pinned tlapm agrees on {total} sources", flush=True)


if __name__ == "__main__":
    main()
