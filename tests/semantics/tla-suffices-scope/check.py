#!/usr/bin/env python3
"""Compare what a named `<n>l. SUFFICES F` makes usable with pinned tlapm's obligations.

`Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples` reads proofs of `Gap` with a named
`<1>s. SUFFICES F` and states each leaf's usable facts in Lean. This script writes a mirror of
each source, runs the pinned tlapm with `-N --printallobs` (no backend is called), and compares
the visible facts of every leaf's obligation with the expected ones below. It then runs the
backends, whose printed obligations expand `<1>s`: inside the step's proof it denotes `F`, and
in the rest of the block it denotes `TRUE` (the empty assumption list of `F`). Finally it checks
that tlapm rejects a citation of `<2>s` outside its block and a `HIDE <1>s` without a `USE`.

The mirror makes the theorem's hypotheses named module assumptions (`Lower`, `Upper`) over
constants `x`, `y`, `flag`, so that, as in the client, they are used only when cited, and
`Gap!Lower`, `Gap!Upper` become `Lower`, `Upper`. Every leaf also cites `Types`, the
declaration domains of `x`, `y` and `flag`, which the client keeps under `ONLY` as well;
`Types` is not compared. `F` is `x + 1 <= y \\/ flag`.

Fact names in the expectations: `<1>s` (Lean `Origin.namedSufficient 1 "s"`), `Lower`, `Upper`,
`Width`, `Small` (the client's cited facts) and `<2>1` (an ordinary step).

Usage: python3 -I tests/semantics/tla-suffices-scope/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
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
EXTENDS Integers
CONSTANT d, x, y, flag
ASSUME Width == d \in Int
ASSUME Small == d <= 1
ASSUME Types == x \in Int /\ y \in Int /\ flag \in BOOLEAN
ASSUME Lower == x < y \/ flag
ASSUME Upper == y < x + d \/ flag

THEOREM Gap == flag
"""

# The proof of `NamedSuffices.Examples`. The header has 10 lines, so it starts on line 11.
CITED = r"""<1>s. SUFFICES x + 1 <= y \/ flag
  BY ONLY <1>s, Upper, Width, Small, Types
<1> QED BY ONLY Lower, Types
"""

JUSTIFICATION = "  BY ONLY <1>s, Upper, Width, Small, Types\n"
QED = "<1> QED BY ONLY Lower, Types\n"
CITED_FACTS = ["<1>s", "Upper", "Width", "Small"]
ABSENT_FACTS = ["Upper", "Width", "Small"]

# (name, edits, client, {source line: expected visible facts}).
CASES = [
    ("Cited", [], "certified (cited_gap, cited_usable)", {
        12: CITED_FACTS,
        13: ["Lower"],
    }),
    ("Plain", [(JUSTIFICATION, "  BY Upper, Width, Small, Types\n")],
     "certified under LeafPolicy.namedSufficient (plain_gap)", {
        12: CITED_FACTS,
    }),
    ("UsedPlain", [(JUSTIFICATION, "  <2> USE <1>s\n  <2> QED BY Upper, Width, Small, Types\n")],
     "the plain obligations", {
        13: ["<1>s"] + CITED_FACTS,
    }),
    ("Nested", [(JUSTIFICATION, "  <2>1. flag\n    BY ONLY <1>s, Upper, Width, Small, Types\n"
                 "  <2> QED BY ONLY <2>1\n")],
     "the nested leaf has the justification's obligation", {
        13: CITED_FACTS,
        14: ["<2>1"],
    }),
    ("Only", [(JUSTIFICATION, "  BY ONLY Upper, Width, Small, Types\n")],
     "absent obligation, refuted (only_invalid)", {
        12: ABSENT_FACTS,
    }),
    ("UsedOnly", [(JUSTIFICATION, "  <2> USE <1>s\n  <2> QED BY ONLY Upper, Width, Small, Types\n")],
     "absent obligation, refuted (usedOnly_invalid)", {
        13: ABSENT_FACTS,
    }),
    ("UsedHidden", [(JUSTIFICATION,
                     "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY Upper, Width, Small, Types\n")],
     "refused: Error.selection", {
        14: ABSENT_FACTS,
    }),
    ("PlainQed", [(QED, "<1> QED BY Lower, Types\n")],
     "refused: Error.status (no SUFFICES assertion in scope)", {
        13: ["Lower"],
    }),
    ("ContinuationCited", [(QED, "<1> QED BY ONLY <1>s, Lower, Types\n")],
     "refused: stepNotInScope <1>s", {
        13: ["<1>s", "Lower"],
    }),
]

# Backend verdicts, and what `<1>s` expands to in each leaf's printed obligation.
# (name, edits, line, proved, expansion of `<1>s` among the leaf's facts)
F = r"x + 1 =< y \/ flag"
VERDICTS = [
    ("Cited", [], None, True, None),
    ("Plain", [(JUSTIFICATION, "  BY Upper, Width, Small, Types\n")], None, True, None),
    ("Only", [(JUSTIFICATION, "  BY ONLY Upper, Width, Small, Types\n")], 12, False, None),
    # Inside the step's proof `<1>s` is `F`: it proves `F` alone.
    ("Denotes", [(JUSTIFICATION, "  <2>1. x + 1 <= y \\/ flag\n    BY ONLY <1>s\n"
                  "  <2> QED BY ONLY <2>1, Upper, Width, Small, Types\n")], 13, True, F),
    # After the step `<1>s` is `TRUE`: it does not prove `F`.
    ("Continuation", [(QED, "<1> QED BY ONLY <1>s, Types\n")], 13, False, "TRUE"),
]

# Sources tlapm rejects, with its message.
REJECTED = [
    ("Later", [("<1>s. SUFFICES x + 1 <= y \\/ flag\n" + JUSTIFICATION + QED,
                "<1>1. flag\n  <2>s. SUFFICES x + 1 <= y \\/ flag\n"
                "    BY ONLY <2>s, Upper, Width, Small, Types\n"
                "  <2> QED BY ONLY Lower, Types\n<1> QED BY ONLY <1>1, <2>s\n")],
     'Operator "<2>s" not found', "refused: stepNotInScope <2>s"),
    ("HiddenUnused", [(JUSTIFICATION, "  <2> HIDE <1>s\n  <2> QED BY Upper, Width, Small, Types\n")],
     "cannot be hidden", "refused: Error.selection"),
]


def source(name, edits):
    proof = CITED
    for old, new in edits:
        if proof.count(old) != 1:
            raise RuntimeError(f"{name}: expected one occurrence of {old!r}")
        proof = proof.replace(old, new)
    return HEADER.format(name=name) + proof + "====\n"


def visible(have, found, line):
    return [fact for fact in have["leaf"](found, line) if fact != "Types"]


def expanded(have, found, line, goal):
    """The facts of each obligation on `line` that proves `goal`, as the backends print it, with
    `<1>s` expanded: the leaf's own obligation (a citation's sub-obligation proves the cited
    fact, so it has another goal unless the citation is `<1>s` itself)."""
    printed = [have["facts"](entry["text"]) for entry in found.values()
               if entry["line"] == line and entry["text"] is not None]
    matching = [facts for facts, proved in printed if " ".join(proved.split()) == goal]
    if not matching:
        raise RuntimeError(f"no obligation of {goal} on line {line}")
    return matching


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
            for line, want in expected.items():
                got = visible(have, found, line)
                if Counter(got) != Counter(want):
                    raise RuntimeError(f"{name}, line {line} ({text.splitlines()[line - 1].strip()}): "
                                       f"tlapm uses {got}, expected {want}")
            print(f"{name}: tlapm's visible facts match ({client})", flush=True)
        for name, edits, line, proved, expansion in VERDICTS:
            (work / f"{name}.tla").write_text(source(name, edits))
            found = have["obligations"](tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            message = "proves every obligation" if proved else "does not prove the leaf"
            if expansion is not None:
                for facts in expanded(have, found, line, F):
                    if expansion not in facts:
                        raise RuntimeError(f"{name}, line {line}: <1>s is not {expansion} in {facts}")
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
