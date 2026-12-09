#!/usr/bin/env python3
"""Compare the unnamed `SUFFICES ASSUME H1, H2 PROVE F` with pinned tlapm.

`Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples` reads proofs of `Gap` with an
unnamed `<1> SUFFICES ASSUME x < y, y < x + d PROVE flag` and states each leaf's usable facts in
Lean. This script writes a mirror of each source, runs the pinned tlapm with `-N --printallobs`
(no backend is called), and compares the visible facts of every leaf's obligation with the
expected ones below. It then runs the backends and checks, in the printed obligation of a leaf,
which readings of the step are facts:

* inside the step's proof, the sequent `ASSUME x < y, y < x + d PROVE flag`, visible uncited,
  and neither assumption;
* in the rest of the block, and in the blocks nested in it, each assumption as its own visible
  fact (component facts), in source order, and neither the sequent nor the conjunction;
* nowhere else: not in a sibling step after the enclosing step, and not under `ONLY`.

It also checks the verdicts that make the Lean fixture discriminating: the justification needs
both hypotheses of the theorem, neither assumption can be proved inside the justification, the
continuation needs both assumptions, `ONLY` drops them, and a sibling block does not see them.

The named step `<1>s` is compared on the same layout, as the contrast the client keeps: there no
assumption is visible uncited in the rest of the block, and `<1>s` denotes their single
conjunction (`tla-sequent-assumptions` checks it further).

The mirror is that of `tla-suffices-scope` (`HEADER`): the theorem's hypotheses become named
module assumptions (`Lower`, `Upper`), used only when cited, and every leaf also cites `Types`,
the declaration domains, which the client keeps under `ONLY` as well; `Types` is not compared.

Usage: python3 -I tests/semantics/tla-sequent-components/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
"""

import argparse
from collections import Counter
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent

# The proof of `SequentComponents.Examples`. The header has 10 lines, so it starts on line 11.
PROOF = r"""<1> SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY Lower, Upper, Width, Types
<1> QED BY Width, Small, Types
"""

STEP = "<1> SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
NAMED = "<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
JUSTIFICATION = "  BY Lower, Upper, Width, Types\n"
ONLY_JUSTIFICATION = "  BY ONLY Lower, Upper, Width, Types\n"
QED = "<1> QED BY Width, Small, Types\n"
ONLY_QED = "<1> QED BY ONLY Width, Small, Types\n"

FIRST, SECOND = "x < y", "y < x + d"
SEQUENT = "ASSUME x < y , y < x + d PROVE flag"
CONJUNCTION = r"/\ x < y /\ y < x + d"

# The step nested in `<1>1`, then a sibling step `<1>2` that must not see its assumptions.
SIBLING = r"""<1>1. flag
  <2> SUFFICES ASSUME x < y, y < x + d PROVE flag
    BY Lower, Upper, Width, Types
  <2> QED BY Width, Small, Types
<1>2. flag
  BY Width, Small, Types
<1> QED BY ONLY <1>2
"""

# (name, edits, client, {source line: expected visible facts}). An edit `(None, text)` replaces
# the whole proof.
CASES = [
    ("Plain", [], "certified (gap): the sequent in the justification, both components after", {
        12: ["GEN", "Lower", "Upper", "Width"],
        13: [FIRST, SECOND, "Width", "Small"],
    }),
    ("Only", [(JUSTIFICATION, ONLY_JUSTIFICATION), (QED, ONLY_QED)],
     "refuted (onlyJustification_invalid, onlyQed_invalid)", {
        12: ["Lower", "Upper", "Width"],
        13: ["Width", "Small"],
    }),
    ("NestedJustification", [(JUSTIFICATION, "  <2>1. flag\n    BY Lower, Upper, Width, Types\n"
                              "  <2> QED BY ONLY <2>1\n")],
     "no component reaches a block nested in the justification", {
        13: ["GEN", "Lower", "Upper", "Width"],
        14: ["<2>1"],
    }),
    ("NestedContinuation", [(QED, "<1>1. flag\n  BY Width, Small, Types\n<1> QED BY ONLY <1>1\n")],
     "both components reach a block nested in the continuation (nested_obligation)", {
        14: [FIRST, SECOND, "Width", "Small"],
    }),
    ("NestedContinuationOnly", [(QED, "<1>1. flag\n  BY ONLY Width, Small, Types\n"
                                 "<1> QED BY ONLY <1>1\n")],
     "refuted (nestedOnly_invalid)", {
        14: ["Width", "Small"],
    }),
    ("DeeperContinuation", [(QED, "<1>1. flag\n  <2>1. flag\n    BY Width, Small, Types\n"
                             "  <2> QED BY ONLY <2>1\n<1> QED BY ONLY <1>1\n")],
     "both components reach every block nested in the continuation", {
        15: [FIRST, SECOND, "Width", "Small"],
    }),
    ("Sibling", [(None, SIBLING)],
     "the sibling step sees no component (sibling_invalid)", {
        13: ["GEN", "Lower", "Upper", "Width"],
        14: [FIRST, SECOND, "Width", "Small"],
        16: ["Width", "Small"],
    }),
    ("Reordered", [(STEP, "<1> SUFFICES ASSUME y < x + d, x < y PROVE flag\n")],
     "certified (reordered_gap): the components in their new order", {
        12: ["GEN", "Lower", "Upper", "Width"],
        13: [SECOND, FIRST, "Width", "Small"],
    }),
    ("Named", [(STEP, NAMED)],
     "the named step: no component, and plain QED is refused (named_refused)", {
        12: ["<1>s", "Lower", "Upper", "Width"],
        13: ["Width", "Small"],
    }),
]

# Backend verdicts, and which readings of the step are facts of the leaf's own obligation, in
# that order: (name, edits, line, proved, present).
VERDICTS = [
    ("Plain", [], None, True, None),
    ("PlainJustification", [], 12, True, [SEQUENT]),
    ("PlainContinuation", [], 13, True, [FIRST, SECOND]),
    # The justification needs both hypotheses: a conditional missing either assumption would
    # prove these (justificationLower_invalid, justificationUpper_invalid).
    ("JustificationLower", [(JUSTIFICATION, "  BY Lower, Width, Types\n")], 12, False, [SEQUENT]),
    ("JustificationUpper", [(JUSTIFICATION, "  BY Upper, Width, Types\n")], 12, False, [SEQUENT]),
    # Neither assumption is a fact inside the step's proof (leakFirst_invalid,
    # leakSecond_invalid).
    ("LeakFirst", [(JUSTIFICATION, "  <2>1. x < y\n    BY Width, Types\n"
                    "  <2> QED BY Lower, Upper, Width, Types\n")], 13, False, [SEQUENT]),
    ("LeakSecond", [(JUSTIFICATION, "  <2>1. y < x + d\n    BY Width, Types\n"
                     "  <2> QED BY Lower, Upper, Width, Types\n")], 13, False, [SEQUENT]),
    # The continuation needs both assumptions (missingSecond_invalid, missingFirst_invalid).
    ("MissingSecond", [(STEP, "<1> SUFFICES ASSUME x < y PROVE flag\n")], 13, False, [FIRST]),
    ("MissingFirst", [(STEP, "<1> SUFFICES ASSUME y < x + d PROVE flag\n")], 13, False,
     [SECOND]),
    # `ONLY` drops the sequent and both components (onlyJustification_invalid, onlyQed_invalid).
    ("OnlyJustification", [(JUSTIFICATION, ONLY_JUSTIFICATION)], 12, False, []),
    ("OnlyQed", [(QED, ONLY_QED)], 13, False, []),
    ("NestedContinuation", [(QED, "<1>1. flag\n  BY Width, Small, Types\n"
                             "<1> QED BY ONLY <1>1\n")], 14, True, [FIRST, SECOND]),
    ("NestedContinuationOnly", [(QED, "<1>1. flag\n  BY ONLY Width, Small, Types\n"
                                 "<1> QED BY ONLY <1>1\n")], 14, False, []),
    ("Sibling", [(None, SIBLING)], 16, False, []),
    ("SiblingContinuation", [(None, SIBLING)], 14, True, [FIRST, SECOND]),
    ("Reordered", [(STEP, "<1> SUFFICES ASSUME y < x + d, x < y PROVE flag\n")], 13, True,
     [SECOND, FIRST]),
    # The named step: plain `QED` sees no component and is not proved; cited, `<1>s` is the
    # conjunction, not the components.
    ("NamedPlainQed", [(STEP, NAMED)], 13, False, []),
    ("NamedCitedQed", [(STEP, NAMED), (QED, "<1> QED BY <1>s, Width, Small, Types\n")], 13, True,
     [CONJUNCTION]),
]

READINGS = [SEQUENT, CONJUNCTION, FIRST, SECOND]


def source(header, name, edits):
    proof = PROOF
    for old, new in edits:
        if old is None:
            proof = new
            continue
        if proof.count(old) != 1:
            raise RuntimeError(f"{name}: expected one occurrence of {old!r}")
        proof = proof.replace(old, new)
    return header.format(name=name) + proof + "====\n"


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
    suffices = runpy.run_path(str(HERE.parent / "tla-suffices-scope" / "check.py"))
    assumptions = runpy.run_path(str(HERE.parent / "tla-sequent-assumptions" / "check.py"))
    header = suffices["HEADER"]
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        if args.tlapm_binary:
            tlapm = theorems["tlapm_version"](args.tlapm_binary)
        else:
            tlapm = theorems["install_tlapm"](None, work, args.tlapm_archive)
        for name, edits, client, expected in CASES:
            text = source(header, name, edits)
            (work / f"{name}.tla").write_text(text)
            found = have["obligations"](tlapm, work, name, prove=False)
            for line, want in expected.items():
                got = suffices["visible"](have, found, line)
                if Counter(got) != Counter(want):
                    raise RuntimeError(f"{name}, line {line} ({text.splitlines()[line - 1].strip()}): "
                                       f"tlapm uses {got}, expected {want}")
            print(f"{name}: tlapm's visible facts match ({client})", flush=True)
        for name, edits, line, proved, present in VERDICTS:
            (work / f"{name}.tla").write_text(source(header, name, edits))
            found = have["obligations"](tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            message = "proves every obligation" if proved else "does not prove the leaf"
            if present is not None:
                facts = assumptions["leaf_facts"](tlapm, work, name, line)
                readings = [fact for fact in facts if fact in READINGS]
                if readings != present:
                    raise RuntimeError(f"{name}, line {line}: the step's facts are {readings}, "
                                       f"expected {present}, in {facts}")
                message += f"; the step's facts are exactly {present or 'none'}, in that order"
            print(f"{name}{'' if line is None else f', line {line}'}: tlapm {message}", flush=True)
    print(f"Pinned tlapm agrees on {len(CASES) + len(VERDICTS)} sources", flush=True)


if __name__ == "__main__":
    main()
