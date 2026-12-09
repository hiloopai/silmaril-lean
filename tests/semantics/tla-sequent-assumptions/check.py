#!/usr/bin/env python3
"""Compare `SUFFICES ASSUME H1, H2 PROVE F` with two ordinary assumptions with pinned tlapm.

`Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples` reads proofs of `Gap` with a
named `<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag` and states each leaf's usable facts in
Lean. This script writes a mirror of each source, runs the pinned tlapm with `-N --printallobs`
(no backend is called), and compares the visible facts of every leaf's obligation with the
expected ones below. It then runs the backends, whose printed obligations expand `<1>s`, and
checks what the label denotes on each side of the step separately:

* inside the step's proof, the sequent `ASSUME x < y, y < x + d PROVE flag`, with neither
  assumption a fact;
* in the rest of the block, the single conjunction `/\\ x < y /\\ y < x + d` (tlapm
  `Proof.Gen.prove_assertion`, `assumed_facts`): one combined fact, not two component facts, and
  neither assumption is visible uncited.

It also checks the verdicts that make the Lean fixture discriminating: each leaf without `<1>s`
fails, `ONLY` drops `<1>s` even after `USE`, `<1>s` in the justification proves the curried
conditional but neither assumption, `<1>s` in the rest of the block proves each assumption, and
dropping either assumption from the step makes the cited `QED` fail. Finally it checks that
tlapm rejects a citation of `<2>s` outside its block.

The unnamed step is compared too, as the contrast: there each assumption is a separate visible
fact in the rest of the block (component facts), and `ONLY` drops both. The client reads it in
`SequentComponents.Examples`, and `tla-sequent-components` compares it further.

The mirror is that of `tla-suffices-scope`: the theorem's hypotheses become named module
assumptions (`Lower`, `Upper`) over constants `d`, `x`, `y`, `flag`, so that, as in the client,
they are used only when cited, and `Gap!Lower`, `Gap!Upper` become `Lower`, `Upper`. Every leaf
also cites `Types`, the declaration domains, which the client keeps under `ONLY` as well;
`Types` is not compared.

Usage: python3 -I tests/semantics/tla-sequent-assumptions/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent

# The proof of `SequentAssumptions.Examples`. The header has 10 lines, so it starts on line 11.
CITED = r"""<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY ONLY <1>s, Lower, Upper, Width, Types
<1> QED BY ONLY <1>s, Width, Small, Types
"""

STEP = "<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
UNNAMED = "<1> SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
JUSTIFICATION = "  BY ONLY <1>s, Lower, Upper, Width, Types\n"
PLAIN_JUSTIFICATION = "  BY Lower, Upper, Width, Types\n"
ONLY_JUSTIFICATION = "  BY ONLY Lower, Upper, Width, Types\n"
QED = "<1> QED BY ONLY <1>s, Width, Small, Types\n"
PLAIN_QED = "<1> QED BY Width, Small, Types\n"

# (name, edits, client, {source line: expected visible facts}).
CASES = [
    ("Cited", [], "certified (gap, cited_usable)", {
        12: ["<1>s", "Lower", "Upper", "Width"],
        13: ["<1>s", "Width", "Small"],
    }),
    ("Plain", [(JUSTIFICATION, PLAIN_JUSTIFICATION), (QED, PLAIN_QED)],
     "plain justification certified (plain_gap); plain QED refused: Error.status", {
        12: ["<1>s", "Lower", "Upper", "Width"],
        13: ["Width", "Small"],
    }),
    ("OnlyJustification", [(JUSTIFICATION, ONLY_JUSTIFICATION)],
     "refuted (onlyJustification_invalid)", {
        12: ["Lower", "Upper", "Width"],
    }),
    ("NestedJustification", [(JUSTIFICATION, "  <2>1. flag\n    BY Lower, Upper, Width, Types\n"
                              "  <2> QED BY ONLY <2>1\n")],
     "neither assumption reaches a block nested in the justification", {
        13: ["<1>s", "Lower", "Upper", "Width"],
    }),
    ("OnlyQed", [(QED, "<1> QED BY ONLY Width, Small, Types\n")],
     "refuted (onlyQed_invalid)", {
        13: ["Width", "Small"],
    }),
    ("UsedQed", [(QED, "<1> USE <1>s\n" + PLAIN_QED)],
     "refused: Error.status (no policy reads the plain continuation)", {
        14: ["<1>s", "Width", "Small"],
    }),
    ("UsedOnlyQed", [(QED, "<1> USE <1>s\n<1> QED BY ONLY Width, Small, Types\n")],
     "refuted (usedOnly_invalid)", {
        14: ["Width", "Small"],
    }),
    ("UsedHiddenQed", [(QED, "<1> USE <1>s\n<1> HIDE <1>s\n" + PLAIN_QED)],
     "refused: Error.status", {
        15: ["Width", "Small"],
    }),
    ("NestedContinuation", [(QED, "<1>1. flag\n  BY ONLY <1>s, Width, Small, Types\n"
                             "<1> QED BY ONLY <1>1\n")],
     "the nested leaf has the continuation's obligation", {
        14: ["<1>s", "Width", "Small"],
    }),
    ("NestedPlainContinuation", [(QED, "<1>1. flag\n  BY Width, Small, Types\n"
                                  "<1> QED BY ONLY <1>1\n")],
     "neither assumption is visible uncited in a nested block", {
        14: ["Width", "Small"],
    }),
    ("Unnamed", [(STEP, UNNAMED), (JUSTIFICATION, PLAIN_JUSTIFICATION), (QED, PLAIN_QED)],
     "read in SequentComponents.Examples: each assumption is a separate visible fact", {
        12: ["GEN", "Lower", "Upper", "Width"],
        13: ["x < y", "y < x + d", "Width", "Small"],
    }),
    ("UnnamedOnly", [(STEP, UNNAMED), (JUSTIFICATION, ONLY_JUSTIFICATION),
                     (QED, "<1> QED BY ONLY Width, Small, Types\n")],
     "read in SequentComponents.Examples: ONLY drops the sequent and both assumptions", {
        12: ["Lower", "Upper", "Width"],
        13: ["Width", "Small"],
    }),
]

SEQUENT = "ASSUME x < y , y < x + d PROVE flag"
CONJUNCTION = r"/\ x < y /\ y < x + d"
COMPONENTS = ["x < y", "y < x + d"]

# Backend verdicts, and what `<1>s` expands to among the facts of the leaf's own obligation.
# (name, edits, line, proved, expansion of `<1>s`)
VERDICTS = [
    ("Cited", [], None, True, None),
    ("CitedJustification", [], 12, True, SEQUENT),
    ("CitedContinuation", [], 13, True, CONJUNCTION),
    # Without `<1>s` neither leaf is proved: each needs it.
    ("PlainQed", [(QED, PLAIN_QED)], 13, False, None),
    ("OnlyJustification", [(JUSTIFICATION, ONLY_JUSTIFICATION)], 12, False, None),
    ("OnlyQed", [(QED, "<1> QED BY ONLY Width, Small, Types\n")], 13, False, None),
    ("UsedOnlyQed", [(QED, "<1> USE <1>s\n<1> QED BY ONLY Width, Small, Types\n")], 14, False,
     None),
    ("UsedQed", [(QED, "<1> USE <1>s\n" + PLAIN_QED)], 14, True, None),
    # The justification needs both hypotheses of the theorem, as well as the sequent: a
    # conditional missing either assumption would prove these (justificationLower_invalid,
    # justificationUpper_invalid).
    ("JustificationLower", [(JUSTIFICATION, "  BY ONLY <1>s, Lower, Width, Types\n")], 12, False,
     None),
    ("JustificationUpper", [(JUSTIFICATION, "  BY ONLY <1>s, Upper, Width, Types\n")], 12, False,
     None),
    # Inside the step's proof `<1>s` is the sequent: it proves the curried conditional, and
    # neither assumption (leakFirst_invalid, leakSecond_invalid).
    ("JustificationSequent", [(JUSTIFICATION, "  <2>1. x < y => (y < x + d => flag)\n"
                               "    BY ONLY <1>s, Width, Types\n"
                               "  <2> QED BY ONLY <2>1, Lower, Upper, Width, Types\n")],
     13, True, SEQUENT),
    ("JustificationNotFirst", [(JUSTIFICATION, "  <2>1. x < y\n    BY ONLY <1>s, Width, Types\n"
                                "  <2> QED " + JUSTIFICATION.strip() + "\n")], 13, False,
     SEQUENT),
    ("JustificationNotSecond", [(JUSTIFICATION, "  <2>1. y < x + d\n    BY ONLY <1>s, Width, Types\n"
                                 "  <2> QED " + JUSTIFICATION.strip() + "\n")], 13, False,
     SEQUENT),
    # After the step `<1>s` is the conjunction: it proves each assumption.
    ("ContinuationFirst", [(QED, "<1>1. x < y\n  BY ONLY <1>s\n" + QED)], 14, True, CONJUNCTION),
    ("ContinuationSecond", [(QED, "<1>1. y < x + d\n  BY ONLY <1>s\n" + QED)], 14, True,
     CONJUNCTION),
    # Dropping either assumption from the step makes the cited `QED` fail (missingSecond_invalid,
    # missingFirst_invalid).
    ("MissingSecond", [(STEP, "<1>s. SUFFICES ASSUME x < y PROVE flag\n")], 13, False, None),
    ("MissingFirst", [(STEP, "<1>s. SUFFICES ASSUME y < x + d PROVE flag\n")], 13, False, None),
    ("UnnamedPlainQed", [(STEP, UNNAMED), (JUSTIFICATION, PLAIN_JUSTIFICATION),
                         (QED, PLAIN_QED)], 13, True, None),
    ("UnnamedOnlyQed", [(STEP, UNNAMED), (JUSTIFICATION, PLAIN_JUSTIFICATION),
                        (QED, "<1> QED BY ONLY Width, Small, Types\n")], 13, False, None),
]

# Sources tlapm rejects, with its message.
REJECTED = [
    ("Later", [(STEP + JUSTIFICATION + QED,
                "<1>1. flag\n  <2>s. SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
                "    BY ONLY <2>s, Lower, Upper, Width, Types\n"
                "  <2> QED BY ONLY <2>s, Width, Small, Types\n"
                "<1> QED BY ONLY <1>1, <2>s\n")],
     'Operator "<2>s" not found', "refused: stepNotInScope <2>s"),
]


def source(suffices, name, edits):
    proof = CITED
    for old, new in edits:
        if proof.count(old) != 1:
            raise RuntimeError(f"{name}: expected one occurrence of {old!r}")
        proof = proof.replace(old, new)
    return suffices["HEADER"].format(name=name) + proof + "====\n"


def normalized(text):
    return " ".join(text.split())


def items(assume):
    """The top-level items of a printed `ASSUME` list, whitespace normalized. Items are separated
    by a comma at the end of a line; a line at the list's own indentation that does not follow
    one continues the item, as the bullets of a conjunction and a nested sequent's `PROVE` do."""
    lines = assume[len("ASSUME "):].split("\n")
    indent = len("ASSUME ")
    found = []
    for number, line in enumerate(lines):
        if number == 0 or (lines[number - 1].rstrip().endswith(",")
                           and len(line) - len(line.lstrip()) == indent):
            found.append(line)
        else:
            found[-1] += " " + line
    return [normalized(item).rstrip(",").strip() for item in found]


def leaf_facts(tlapm, work, name, line):
    """The facts of the leaf's own obligation on `line` as the backends print it. The leaf's own
    obligation is the one whose unexpanded goal (its first printed form) is not a fact name; a
    citation's sub-obligation proves the cited name."""
    output = subprocess.run(
        [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "--printallobs", f"{name}.tla"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600).stdout
    texts = {}
    for block in output.split("@!!BEGIN")[1:]:
        fields = dict(re.findall(r"^@!!(\w+):(.*)$", block, re.MULTILINE))
        if fields.get("type") != "obligation" or int(fields["loc"].split(":")[0]) != line:
            continue
        text = re.search(r"^@!!obl:\n?(.*?)^@!!END", block + "@!!END", re.MULTILINE | re.DOTALL)
        if text:
            texts.setdefault(fields["id"], []).append(text.group(1))
    own = []
    for printed in texts.values():
        first = re.match(r"\s*ASSUME .*\nPROVE\s+(.*?)\s*$", printed[0], re.DOTALL).group(1)
        if re.fullmatch(r"<\d+>\w+|[A-Z]\w*", first.strip()):
            continue
        assume = re.match(r"\s*(ASSUME .*)\nPROVE", printed[-1], re.DOTALL).group(1)
        own.append([item for item in items(assume)
                    if not item.startswith("NEW ") and " == " not in item])
    if len(own) != 1:
        raise RuntimeError(f"{name}: expected one leaf obligation on line {line}, found {len(own)}")
    return own[0]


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
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        if args.tlapm_binary:
            tlapm = theorems["tlapm_version"](args.tlapm_binary)
        else:
            tlapm = theorems["install_tlapm"](None, work, args.tlapm_archive)
        for name, edits, client, expected in CASES:
            text = source(suffices, name, edits)
            (work / f"{name}.tla").write_text(text)
            found = have["obligations"](tlapm, work, name, prove=False)
            for line, want in expected.items():
                got = suffices["visible"](have, found, line)
                if Counter(got) != Counter(want):
                    raise RuntimeError(f"{name}, line {line} ({text.splitlines()[line - 1].strip()}): "
                                       f"tlapm uses {got}, expected {want}")
            print(f"{name}: tlapm's visible facts match ({client})", flush=True)
        for name, edits, line, proved, expansion in VERDICTS:
            (work / f"{name}.tla").write_text(source(suffices, name, edits))
            found = have["obligations"](tlapm, work, name, prove=True)
            entries = [entry for entry in found.values() if line is None or entry["line"] == line]
            actual = bool(entries) and all(entry["closed"] for entry in entries)
            if actual != proved:
                raise RuntimeError(f"unexpected tlapm verdict for {name}, line {line}")
            message = "proves every obligation" if proved else "does not prove the leaf"
            if expansion is not None:
                facts = leaf_facts(tlapm, work, name, line)
                if expansion not in facts:
                    raise RuntimeError(f"{name}, line {line}: <1>s is not {expansion} in {facts}")
                others = [SEQUENT, CONJUNCTION, *COMPONENTS]
                leaked = [other for other in others if other != expansion and other in facts]
                if leaked:
                    raise RuntimeError(f"{name}, line {line}: {leaked} are facts in {facts}")
                message += f"; <1>s is {expansion}, and no other reading is a fact"
            print(f"{name}{'' if line is None else f', line {line}'}: tlapm {message}", flush=True)
        for name, edits, error, client in REJECTED:
            (work / f"{name}.tla").write_text(source(suffices, name, edits))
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
