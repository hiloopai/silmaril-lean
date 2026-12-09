#!/usr/bin/env python3
"""Compare an unnamed `SUFFICES ASSUME NEW x \\in S, NEW y \\in T(x), H(x, y) PROVE F` with pinned tlapm.

`ProofFrontEnd.prepare` reads an unnamed
`SUFFICES ASSUME NEW x₁ \\in S₁, …, NEW xₘ \\in Sₘ, H₁, …, Hₖ PROVE F` with `m ≥ 1` bounded `NEW`
constants followed by `k ≥ 0` ordinary formula assumptions, other than the lone `NEW`
(`mixedSteps` and the guards after it in `Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean`).
`tests/semantics/tla-suffices-new-telescope` audits `k = 0` and
`tests/semantics/tla-suffices-new-assumptions` audits `m = 1`. This script audits the combination,
`m ≥ 2` and `k ≥ 1`, without extrapolating from either: it writes mirrors of such proofs, runs the
pinned tlapm with `-N --printallobs` (no backend is called) and compares, for every leaf, its
visible facts and which of `x` and `y` are declared there, with which domain and in which order.
It then runs the backends for the verdicts, and checks the sources tlapm rejects or accepts beyond
what the client models:

* in the step's proof, and in the blocks nested in it, the sequent
  `ASSUME NEW CONSTANT x \\in D, NEW CONSTANT y \\in F(x), G(x, y) PROVE y \\in E` (the client's
  `\\A x \\in D : \\A y \\in F(x) : G(x, y) => y \\in E`, `FactRef.sufficient`) is visible uncited
  and `ONLY` drops it; neither `x` nor `y` is declared there, the assumption is not a fact there,
  and naming `x` or `y` is an error;
* in the rest of the block, and in the blocks nested in it, `x` and then `y` are declared, as
  `NEW CONSTANT x \\in D` and `NEW CONSTANT y \\in F(x)`: the later domain mentions the earlier
  constant, and `ONLY` keeps both (the client's declaration domains, in source order). Each
  assumption, here `G(x, y)`, which mentions both constants, is its own visible fact, in source
  order, and `ONLY` drops it (the client's `FactRef.component`, one per assumption);
* after the enclosing block, in a later sibling step or theorem, neither `x`, `y` nor an
  assumption is visible.

tlapm also accepts two `NEW`s of one name, a `NEW` of a name already declared, an assumption that
rebinds a `NEW` (it renames the inner binder, `x_1`, `C_1`, `y_1`), a `NEW` after an assumption
and an assumption before every `NEW`. The client refuses the first three (`conflictingName`) and
the last two (`unsupportedSuffices`: only `NEW`s, then formulas, are modelled). It also refuses to
certify the declarations in the other order, which the backends prove from the swapped sequent:
the exact checker does not reorder quantifiers. No refusal certifies anything tlapm would not.

The goal `y \\in E` needs the assumption `G(x, y)`, both declaration domains and the cited module
assumption `Mono`, so the verdicts discriminate: without the assumption or `Mono` the
continuation fails. The Lean examples use the goals the exact checker can match.

Usage: python3 -I tests/semantics/tla-suffices-new-mixed/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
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
CONSTANT C, D, E, F(_), G(_, _)
ASSUME A == C = 1
ASSUME Mono == \A a \in D : \A b \in F(a) : G(a, b) => b \in E
"""

# The header has 4 lines, so the theorem is on line 5 and the proof starts on line 6.
BASE = r"""THEOREM T == \A x \in D : \A y \in F(x) : G(x, y) => y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in F(x), G(x, y) PROVE y \in E
  OBVIOUS
<1> QED BY Mono
"""

THEOREM = "THEOREM T == \\A x \\in D : \\A y \\in F(x) : G(x, y) => y \\in E\n"
STEP = "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x), G(x, y) PROVE y \\in E\n"
JUSTIFICATION = "  OBVIOUS\n"
QED = "<1> QED BY Mono\n"
X = r"NEW CONSTANT x \in D"
Y = r"NEW CONSTANT y \in F(x)"
H = "G(x, y)"
SECOND = r"x \in E"
TWO = [(THEOREM + STEP,
        "THEOREM T == \\A x \\in D : \\A y \\in F(x) : G(x, y) => (x \\in E => y \\in E)\n"
        "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x), G(x, y), x \\in E PROVE y \\in E\n")]
# The step in the proof of `<1>1`, then a sibling `<1>2` after the enclosing block.
SIBLING = (STEP + JUSTIFICATION + QED,
           "<1>1. \\A x \\in D : \\A y \\in F(x) : G(x, y) => y \\in E\n"
           "  <2> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x), G(x, y) PROVE y \\in E\n"
           "    OBVIOUS\n  <2> QED BY Mono\n"
           "<1>2. {sibling}\n  BY A\n<1> QED BY ONLY <1>1\n")

# (name, edits, client reading, {source line: (expected visible facts, declarations in order)}).
# `GEN` is the step's unnamed sequent (tlapm's `<1>_aN`). The assumptions among the visible facts
# must also appear in the expected order.
CASES = [
    ("Base", [], "certified (MixedSteps.Needed): the sequent before; the assumption and both "
     "domains after", {
        7: (["GEN"], []),
        8: ([H, "Mono"], [X, Y]),
    }),
    ("UncitedJustification", [(JUSTIFICATION, "  BY A\n")],
     "the sequent is visible uncited, beside a citation; no assumption, no declaration", {
        7: (["GEN", "A"], []),
    }),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY A\n")],
     "ONLY drops the sequent: not certified (MixedSteps.OnlyJustification)", {
        7: (["A"], []),
    }),
    ("NestedJustification",
     [(JUSTIFICATION, "  <2>1. \\A u \\in D : \\A v \\in F(u) : G(u, v) => v \\in E\n"
                      "    OBVIOUS\n  <2> QED BY ONLY <2>1\n")],
     "the nested leaves see the sequent, no assumption and no declaration "
     "(MixedSteps.NestedJustification)", {
        8: (["GEN"], []),
        9: (["<2>1"], []),
    }),
    ("OnlyContinuation", [(QED, "<1> QED BY ONLY Mono\n")],
     "ONLY drops the assumption and keeps both domains, in order (MixedSteps.OnlyComponent)", {
        8: (["Mono"], [X, Y]),
    }),
    ("UsedContinuation", [(QED, "<1> USE A\n<1> QED BY Mono\n")],
     "the USEd fact joins the assumption", {
        9: ([H, "A", "Mono"], [X, Y]),
    }),
    ("UsedOnlyContinuation", [(QED, "<1> USE A\n<1> QED BY ONLY Mono\n")],
     "ONLY drops the USEd fact and the assumption, and keeps both domains (MixedSteps.Domains)", {
        9: (["Mono"], [X, Y]),
    }),
    ("NestedContinuation",
     [(QED, "<1>1. y \\in E\n  <2>1. y \\in F(x)\n    BY ONLY A\n  <2> QED BY Mono\n"
            "<1> QED BY ONLY <1>1\n")],
     "the assumption and both declarations reach the nested block; ONLY keeps the declarations "
     "(MixedSteps.NestedContinuation)", {
        10: (["A"], [X, Y]),
        11: ([H, "Mono"], [X, Y]),
        12: (["<1>1"], [X, Y]),
    }),
    ("Two", TWO, "each assumption its own fact, in source order (MixedSteps.Two)", {
        7: (["GEN"], []),
        8: ([H, SECOND, "Mono"], [X, Y]),
    }),
    ("Sibling", [(SIBLING[0], SIBLING[1].format(sibling="C = 1"))],
     "neither the assumption nor a declaration reaches a later sibling (MixedSteps.InStep)", {
        8: (["GEN"], []),
        9: ([H, "Mono"], [X, Y]),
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
    # The dependent domain is usable under ONLY, at the earlier constant (MixedSteps.Needed).
    ("DependentDomain", [(QED, "<1>1. y \\in F(x)\n  BY ONLY A\n<1> QED BY Mono\n")], 9, True),
    # Omitting the assumption from the step: the justification still holds, but the
    # continuation cannot prove `y \in E` (MixedSteps.MissingFormula).
    ("MissingFormula", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x) PROVE y \\in E\n")],
     7, True),
    ("MissingFormulaContinuation",
     [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x) PROVE y \\in E\n")], 8, False),
    # An independent domain for `y` does not justify the theorem's dependent one
    # (MixedSteps.IndependentDomain).
    ("IndependentDomain",
     [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in E, G(x, y) PROVE y \\in E\n")], 7, False),
    # Two assumptions: the curried theorem, the client's reading, is proved.
    ("Two", TWO, None, True),
    # The backends prove the exchanged sequent too; the exact checker does not reorder
    # (MixedSteps.Exchanged is not certified).
    ("Exchanged", [(THEOREM + STEP,
                    "THEOREM T == \\A x \\in D : \\A y \\in E : G(x, y) => y \\in E\n"
                    "<1> SUFFICES ASSUME NEW y \\in E, NEW x \\in D, G(x, y) PROVE y \\in E\n")],
     7, True),
]

# Sources tlapm rejects, with its message, and what the client does.
REJECTED = [
    ("XInJustification", [(JUSTIFICATION, "  BY A, x \\in D\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("YInJustification", [(JUSTIFICATION, "  BY A, y = y\n")],
     'Operator "y" not found', "refused: unknownName y"),
    ("Forward", [(STEP, "<1> SUFFICES ASSUME NEW y \\in F(x), NEW x \\in D, G(x, y) PROVE y \\in E\n")],
     'Operator "x" not found', "refused: unknownName x"),
    ("YAfterBlock", [(SIBLING[0], SIBLING[1].format(sibling="y = y"))],
     'Operator "y" not found', "refused: unknownName y"),
    ("YInLaterTheorem", [(QED, QED + "THEOREM U == y = y\n")],
     'Operator "y" not found', "refused: unknownName y"),
]

# Sources tlapm accepts and the client refuses, with the name tlapm gives the shadowing binder
# in its obligations, or None when nothing is renamed.
REFUSED = [
    ("Duplicate", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW x \\in F(x), G(x, x) PROVE x \\in E\n")],
     "x_1", "conflictingName"),
    ("DeclaredName", [(STEP, "<1> SUFFICES ASSUME NEW x \\in D, NEW C \\in F(x), G(x, C) PROVE C \\in E\n")],
     "C_1", "conflictingName"),
    ("CapturingAssumption",
     [(THEOREM + STEP,
       "THEOREM T == \\A x \\in D : \\A y \\in F(x) : (\\E y \\in D : G(x, y)) => y \\in E\n"
       "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in F(x), \\E y \\in D : G(x, y) PROVE y \\in E\n")],
     "y_1", "conflictingName"),
    ("Interleaved",
     [(THEOREM + STEP,
       "THEOREM T == \\A x \\in D : G(x, x) => \\A y \\in F(x) : y \\in E\n"
       "<1> SUFFICES ASSUME NEW x \\in D, G(x, x), NEW y \\in F(x) PROVE y \\in E\n")],
     None, "unsupportedSuffices: only NEWs, then formulas, are modelled"),
    ("AssumptionFirst",
     [(THEOREM + STEP,
       "THEOREM T == G(C, C) => \\A x \\in D : \\A y \\in F(x) : y \\in E\n"
       "<1> SUFFICES ASSUME G(C, C), NEW x \\in D, NEW y \\in F(x) PROVE y \\in E\n")],
     None, "unsupportedSuffices: only NEWs, then formulas, are modelled"),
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
    if re.search(r"NEW CONSTANT [xyC]_\d", flat):
        raise RuntimeError(f"a renamed declaration:\n{printed}")
    found = sorted((match.start(), item) for item in (X, Y)
                   for match in re.finditer(re.escape(item), flat))
    return [item for _, item in found]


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
