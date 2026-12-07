#!/usr/bin/env python3
"""Compare the facts the client selects after `HAVE` steps with pinned tlapm's obligations.

`Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples` reads proofs of `Gap` with an unnamed
and a named `HAVE` cut under `LeafPolicy.had.or .namedHad`, with unnamed steps read exactly,
and states each plain leaf's usable facts in Lean. This script writes a mirror of each of those
sources, runs the pinned tlapm with `-N --printallobs` (no backend is called), and compares the
visible facts of every leaf's obligation with the expected selection below. It also runs the
backends on the two mixed proofs and on one leaf without its `HAVE` fact.

tlapm rejects citations of theorem hypotheses (`Gap!Upper`: "Subexpression of ASSUME/PROVE uses
identifiers declared therein"), and makes every hypothesis of the theorem visible. So the
mirror drops the hypotheses no leaf here cites (`Lower`, `Noise`, `x = y`), keeps `Upper`
unlabelled, and proves `x < y => flag`, the step both blocks assert; `<1> QED BY ONLY <1>1`
stands for `<1> QED BY ONLY <1>1, Gap!Lower`. A leaf that cites `Gap!Upper` in Lean sees the
visible `Upper` in tlapm, except under `ONLY`, which hides it there.

Fact names in the expectations:

* `UPPER` is `y < x + d \\/ flag`; `F` is `x + 1 =< y /\\ ~flag`, the formula of an unnamed
  `HAVE` (Lean `Origin.had`);
* `<2>h` is the formula of the named `HAVE` (Lean `Origin.namedHad 2 "h"`), or its sequent in its
  implicit proof (Lean `Origin.step 2 "h"`); `GEN` is the generated sequent of an unnamed
  `HAVE`'s implicit proof (Lean `Origin.antecedent`);
* `Width`, `Small`, `Spare` are the module assumptions, and `<1>1`, `<2>1` ordinary steps.

The declaration domains are kept by both and not compared. The `client` column says what the
Lean fixture does with the same source.

Usage: python3 -I tests/semantics/tla-have-scope/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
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
CONSTANT d
ASSUME Width == d \in Int
ASSUME Small == d <= 1
ASSUME Spare == d = 0

THEOREM Gap == ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN,
                      y < x + d \/ flag
               PROVE  x < y => flag
"""

CONSECUTIVE = r"""<1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag
  <2> QED BY Width, Small
<1>2. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2> USE <2>h
  <2> QED BY Width, Small
<1> QED BY ONLY <1>1
"""

NESTED = r"""<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2>1. x < y => flag
    <3> HAVE x + 1 <= y /\ ~flag
    <3> QED BY Width, Small
  <2> USE <2>h
  <2> QED BY Width, Small
<1> QED BY ONLY <1>1
"""

UNNAMED_QED = "  <2> QED BY Width, Small\n<1>2."
NAMED_USE = "  <2> USE <2>h\n"
NAMED_QED = "  <2> USE <2>h\n  <2> QED BY Width, Small\n"

# (name, proof, edits, client, {source line: expected visible facts}). Line numbers are those
# of the mirror; the header has 10 lines, so the proof starts on line 11.
CASES = [
    ("Consecutive", CONSECUTIVE, [], "certified (consecutive_gap, consecutive_usable)", {
        12: ["GEN"],
        13: ["UPPER", "F", "Width", "Small"],
        15: ["<2>h"],
        17: ["UPPER", "<2>h", "Width", "Small"],
        18: ["<1>1"],
    }),
    ("OnlyUnnamed", CONSECUTIVE, [(UNNAMED_QED, "  <2> QED BY ONLY Width, Small\n<1>2.")],
     "absent obligation, refuted (onlyUnnamed_invalid)", {
        13: ["Width", "Small"],
    }),
    ("Unused", CONSECUTIVE, [(NAMED_USE, "")], "absent obligation, refuted (unused_invalid)", {
        16: ["UPPER", "Width", "Small"],
    }),
    ("Hidden", CONSECUTIVE, [(NAMED_USE, "  <2> USE <2>h\n  <2> HIDE <2>h\n")],
     "absent obligation, refuted (hidden_invalid)", {
        18: ["UPPER", "Width", "Small"],
    }),
    ("HiddenCited", CONSECUTIVE,
     [(NAMED_QED, "  <2> USE <2>h\n  <2> HIDE <2>h\n  <2> QED BY <2>h, Width, Small\n")],
     "certified obligations", {
        18: ["UPPER", "<2>h", "Width", "Small"],
    }),
    ("UsedOnly", CONSECUTIVE, [(NAMED_QED, "  <2> USE <2>h\n  <2> QED BY ONLY Width, Small\n")],
     "absent obligation, refuted (usedOnly_invalid)", {
        17: ["Width", "Small"],
    }),
    ("Labelled", CONSECUTIVE, [(NAMED_USE, "  <2>1. x + 1 <= y /\\ ~flag\n    BY <2>h\n")],
     "absent obligation, refuted (labelled_invalid)", {
        17: ["UPPER", "<2>h"],
        18: ["UPPER", "Width", "Small"],
    }),
    ("UsedStep", CONSECUTIVE,
     [(NAMED_USE, "  <2>1. x + 1 <= y /\\ ~flag\n    BY <2>h\n  <2> USE <2>1\n")],
     "refused: Error.selection", {
        19: ["UPPER", "<2>1", "Width", "Small"],
    }),
    ("UsedSpare", CONSECUTIVE, [(UNNAMED_QED, "  <2> USE Spare\n" + UNNAMED_QED)],
     "refused: Error.selection", {
        14: ["UPPER", "F", "Spare", "Width", "Small"],
    }),
    ("UsedEarlierStep", CONSECUTIVE, [(NAMED_USE, "  <2> USE <2>h, <1>1\n")],
     "refused: Error.selection", {
        17: ["UPPER", "<2>h", "<1>1", "Width", "Small"],
    }),
    ("PlainQed", CONSECUTIVE, [("<1> QED BY ONLY <1>1", "<1> QED BY <1>1")],
     "refused: Error.status (no HAVE formula in scope)", {
        18: ["UPPER", "<1>1"],
    }),
    ("Nested", NESTED, [], "certified (nested_gap)", {
        12: ["<2>h"],
        14: ["GEN"],
        15: ["UPPER", "F", "Width", "Small"],
        17: ["UPPER", "<2>h", "Width", "Small"],
        18: ["<1>1"],
    }),
    ("NestedUsedEarly", NESTED,
     [(NAMED_USE, ""), ("  <2>1. x < y => flag\n", "  <2> USE <2>h\n  <2>1. x < y => flag\n")],
     "both formulas usable at <3> QED", {
        16: ["UPPER", "<2>h", "F", "Width", "Small"],
        17: ["UPPER", "<2>h", "Width", "Small"],
    }),
]

# Backend verdicts: every obligation of the two mixed proofs is proved, and the leaf without
# its `HAVE` fact is not.
VERDICTS = [("Consecutive", None, True), ("Nested", None, True), ("Unused", 16, False)]

NAMES = {r"y < x + d \/ flag": "UPPER", r"x + 1 =< y /\ ~flag": "F"}


def source(name, proof, edits):
    for old, new in edits:
        if proof.count(old) != 1:
            raise RuntimeError(f"{name}: expected one occurrence of {old!r}")
        proof = proof.replace(old, new)
    return HEADER.format(name=name) + proof + "====\n"


def obligations(tlapm, work, name, prove):
    command = [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "--printallobs"]
    if not prove:
        command.append("-N")
    output = subprocess.run(command + [f"{name}.tla"], cwd=work, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600).stdout
    found = {}
    for block in output.split("@!!BEGIN")[1:]:
        fields = dict(re.findall(r"^@!!(\w+):(.*)$", block, re.MULTILINE))
        if fields.get("type") in ("error", "warning"):
            raise RuntimeError(f"tlapm reported a problem for {name}:\n{output}")
        if fields.get("type") != "obligation":
            continue
        entry = found.setdefault(fields["id"], {"line": int(fields["loc"].split(":")[0]),
                                                "closed": False, "text": None})
        entry["closed"] |= fields.get("status", "") in ("proved", "trivial")
        text = re.search(r"^@!!obl:(.*?)^@!!END", block + "@!!END", re.MULTILINE | re.DOTALL)
        if text:
            entry["text"] = text.group(1)
    if not found:
        raise RuntimeError(f"tlapm generated no obligations for {name}:\n{output}")
    return found


def facts(text):
    """The visible facts and the goal of a printed obligation."""
    assume, goal = re.match(r"\s*ASSUME (.*)\nPROVE\s+(.*?)\s*$", text, re.DOTALL).groups()
    visible = []
    for item in re.split(r"\s*,\s*\n\s*", assume.strip()):
        item = item.strip().rstrip(",").strip()
        if item.startswith("NEW ") or " == " in item:
            continue
        item = re.sub(r"^<\d+>_a\d+$", "GEN", item)
        visible.append(NAMES.get(item, item))
    return visible, goal


def leaf(found, line):
    """The main obligation of a leaf: not the sub-obligation of one of its citations."""
    main = []
    for entry in found.values():
        if entry["line"] != line or entry["text"] is None:
            continue
        _, goal = facts(entry["text"])
        if not re.fullmatch(r"<\d+>\w+|[A-Z]\w*", goal):
            main.append(entry)
    if len(main) != 1:
        raise RuntimeError(f"expected one leaf obligation on line {line}, found {len(main)}")
    return facts(main[0]["text"])[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tlapm-binary", type=Path,
                        help="an installed tlapm built from an accepted commit, instead of downloading it")
    parser.add_argument("--tlapm-archive", type=Path,
                        help="a local copy of an accepted TLAPS archive, instead of downloading it")
    args = parser.parse_args()
    theorems = runpy.run_path(str(HERE.parent / "tla-instance-theorems" / "check.py"))
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        if args.tlapm_binary:
            tlapm = theorems["tlapm_version"](args.tlapm_binary)
        else:
            tlapm = theorems["install_tlapm"](None, work, args.tlapm_archive)
        sources = {}
        for name, proof, edits, client, expected in CASES:
            sources[name] = source(name, proof, edits)
            (work / f"{name}.tla").write_text(sources[name])
            found = obligations(tlapm, work, name, prove=False)
            for line, want in expected.items():
                got = leaf(found, line)
                if Counter(got) != Counter(want):
                    text = sources[name].splitlines()[line - 1].strip()
                    raise RuntimeError(f"{name}, line {line} ({text}): tlapm uses {got}, "
                                       f"expected {want}")
            print(f"{name}: tlapm's visible facts match ({client})", flush=True)
        for name, line, proved in VERDICTS:
            found = obligations(tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            print(f"{name}{'' if line is None else f', line {line}'}: tlapm "
                  f"{'proves every obligation' if proved else 'does not prove the leaf'}",
                  flush=True)
    print(f"Pinned tlapm agrees on {len(CASES)} sources", flush=True)


if __name__ == "__main__":
    main()
