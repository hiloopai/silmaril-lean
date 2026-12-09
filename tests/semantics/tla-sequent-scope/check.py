#!/usr/bin/env python3
"""Compare what a named `<n>l. SUFFICES ASSUME H PROVE F` makes usable with pinned tlapm.

`Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples` reads proofs of `Gap` with a
named `<1>s. SUFFICES ASSUME x < y PROVE flag` and states each leaf's usable facts in Lean. This
script writes a mirror of each source, runs the pinned tlapm with `-N --printallobs` (no backend
is called), and compares the visible facts of every leaf's obligation with the expected ones
below. It then runs the backends, whose printed obligations expand `<1>s`, and checks what the
label denotes on each side of the step separately: the sequent `ASSUME x < y PROVE flag` inside
the step's proof, and `H` (`x < y`) in the rest of the block. Finally it checks that tlapm
rejects a citation of `<2>s` outside its block and a `HIDE <1>s` without a `USE`.

The unnamed step is compared too, as a control: there `H` is visible uncited in the rest of the
block, and for the named step it is not.

The mirror is that of `tla-suffices-scope`: the theorem's hypotheses become named module
assumptions (`Lower`, `Upper`) over constants `x`, `y`, `flag`, so that, as in the client, they
are used only when cited, and `Gap!Lower`, `Gap!Upper` become `Lower`, `Upper`. Every leaf also
cites `Types`, the declaration domains, which the client keeps under `ONLY` as well; `Types` is
not compared.

Fact names in the expectations: `<1>s` (Lean `Origin.namedSufficient 1 "s"` in the step's
proof, `Origin.step 1 "s"` after it), `Lower`, `Upper`, `Width`, `Small` (the client's cited
facts), `<2>1` (an ordinary step), `GEN` (the unnamed step's generated name for its sequent) and
`x < y` (the unnamed step's visible `H`).

Usage: python3 -I tests/semantics/tla-sequent-scope/check.py [--tlapm-binary PATH | --tlapm-archive PATH]
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent

# The proof of `NamedSequentSuffices.Examples`. The header has 10 lines, so it starts on line 11.
CITED = r"""<1>s. SUFFICES ASSUME x < y PROVE flag
  BY ONLY <1>s, Lower, Types
<1> QED BY ONLY <1>s, Upper, Width, Small, Types
"""

STEP = "<1>s. SUFFICES ASSUME x < y PROVE flag\n"
JUSTIFICATION = "  BY ONLY <1>s, Lower, Types\n"
QED = "<1> QED BY ONLY <1>s, Upper, Width, Small, Types\n"
QED_FACTS = ["Upper", "Width", "Small"]

# (name, edits, client, {source line: expected visible facts}).
CASES = [
    ("Cited", [], "certified (cited_gap, cited_usable)", {
        12: ["<1>s", "Lower"],
        13: ["<1>s"] + QED_FACTS,
    }),
    ("Plain", [(JUSTIFICATION, "  BY Lower, Types\n"), (QED, "<1> QED BY Upper, Width, Small, Types\n")],
     "plain justification certified (plain_gap); plain QED refused: Error.status", {
        12: ["<1>s", "Lower"],
        13: QED_FACTS,
    }),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY Lower, Types\n")],
     "refuted (onlyJustification_invalid)", {
        12: ["Lower"],
    }),
    ("UsedPlainJustification", [(JUSTIFICATION, "  <2> USE <1>s\n  <2> QED BY Lower, Types\n")],
     "the plain justification's obligation (the USE adds a copy of the same fact)", {
        13: ["<1>s", "<1>s", "Lower"],
    }),
    ("UsedHiddenJustification",
     [(JUSTIFICATION, "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY Lower, Types\n")],
     "refused: Error.selection", {
        14: ["Lower"],
    }),
    ("NestedJustification", [(JUSTIFICATION, "  <2>1. flag\n    BY ONLY <1>s, Lower, Types\n"
                              "  <2> QED BY ONLY <2>1\n")],
     "the nested leaf has the justification's obligation", {
        13: ["<1>s", "Lower"],
        14: ["<2>1"],
    }),
    ("OnlyQed", [(QED, "<1> QED BY ONLY Upper, Width, Small, Types\n")],
     "refuted (onlyQed_invalid)", {
        13: QED_FACTS,
    }),
    ("UsedQed", [(QED, "<1> USE <1>s\n<1> QED BY Upper, Width, Small, Types\n")],
     "refused: Error.status (no policy reads the plain continuation)", {
        14: ["<1>s"] + QED_FACTS,
    }),
    ("UsedHiddenQed", [(QED, "<1> USE <1>s\n<1> HIDE <1>s\n<1> QED BY Upper, Width, Small, Types\n")],
     "refused: Error.status", {
        15: QED_FACTS,
    }),
    ("UsedOnlyQed", [(QED, "<1> USE <1>s\n<1> QED BY ONLY Upper, Width, Small, Types\n")],
     "refuted (usedOnly_invalid)", {
        14: QED_FACTS,
    }),
    ("NestedContinuation", [(QED, "<1>1. flag\n  <2>1. flag\n    BY ONLY <1>s, Upper, Width, Small, Types\n"
                             "  <2> QED BY ONLY <2>1\n<1> QED BY ONLY <1>1\n")],
     "the nested leaf has the continuation's obligation", {
        15: ["<1>s"] + QED_FACTS,
    }),
    ("NestedPlainContinuation", [(QED, "<1>1. flag\n  BY Upper, Width, Small, Types\n"
                                  "<1> QED BY ONLY <1>1\n")],
     "H is not visible in a nested block either", {
        14: QED_FACTS,
    }),
    ("Unnamed", [(STEP, "<1> SUFFICES ASSUME x < y PROVE flag\n"),
                 (JUSTIFICATION, "  BY Lower, Types\n"),
                 (QED, "<1> QED BY Upper, Width, Small, Types\n")],
     "control: SequentSuffices.Examples, where H is visible uncited", {
        12: ["GEN", "Lower"],
        13: ["x < y"] + QED_FACTS,
    }),
]

SEQUENT = "ASSUME x < y PROVE flag"
H = "x < y"

# Backend verdicts, and what `<1>s` expands to in the leaf's printed obligation.
# (name, edits, line, proved, expansion of `<1>s` among the leaf's facts)
VERDICTS = [
    ("Cited", [], None, True, None),
    ("CitedJustification", [], 12, True, SEQUENT),
    ("CitedContinuation", [], 13, True, H),
    # Without `<1>s` the plain `QED` is not proved: `H` is not visible uncited.
    ("PlainQed", [(QED, "<1> QED BY Upper, Width, Small, Types\n")], 13, False, None),
    ("UnnamedPlainQed", [(STEP, "<1> SUFFICES ASSUME x < y PROVE flag\n"),
                         (JUSTIFICATION, "  BY Lower, Types\n"),
                         (QED, "<1> QED BY Upper, Width, Small, Types\n")], 13, True, None),
    ("OnlyJustification", [(JUSTIFICATION, "  BY ONLY Lower, Types\n")], 12, False, None),
    ("OnlyQed", [(QED, "<1> QED BY ONLY Upper, Width, Small, Types\n")], 13, False, None),
    # Inside the step's proof `<1>s` is the sequent: it proves `H => F`, not `H`.
    ("JustificationSequent", [(JUSTIFICATION, "  <2>1. x < y => flag\n    BY ONLY <1>s\n"
                               "  <2> QED BY ONLY <2>1, Lower, Types\n")], 13, True, SEQUENT),
    ("JustificationNotH", [(JUSTIFICATION, "  <2>1. x < y\n    BY ONLY <1>s, Types\n"
                            "  <2> QED BY ONLY <1>s, Lower, Types\n")], 13, False, SEQUENT),
    # After the step `<1>s` is `H`: it proves `H`.
    ("ContinuationH", [(QED, "<1>1. x < y\n  BY ONLY <1>s\n"
                        "<1> QED BY ONLY <1>1, Upper, Width, Small, Types\n")], 14, True, H),
]

# Sources tlapm rejects, with its message.
REJECTED = [
    ("Later", [(STEP + JUSTIFICATION + QED,
                "<1>1. flag\n  <2>s. SUFFICES ASSUME x < y PROVE flag\n"
                "    BY ONLY <2>s, Lower, Types\n"
                "  <2> QED BY ONLY <2>s, Upper, Width, Small, Types\n"
                "<1> QED BY ONLY <1>1, <2>s\n")],
     'Operator "<2>s" not found', "refused: stepNotInScope <2>s"),
    ("HiddenUnusedJustification", [(JUSTIFICATION, "  <2> HIDE <1>s\n  <2> QED BY Lower, Types\n")],
     "proof.Gen.set_expr", "refused: Error.selection"),
    ("HiddenUnusedQed", [(QED, "<1> HIDE <1>s\n<1> QED BY Upper, Width, Small, Types\n")],
     "proof.Gen.set_expr", "refused here only because the QED is plain (Error.status); the front "
     "end treats HIDE of an unused name as a no-op"),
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


def leaf_facts(tlapm, work, name, line):
    """The facts of the leaf's own obligation on `line` as the backends print it, whitespace
    normalized. The leaf's own obligation is the one whose unexpanded goal (its first printed
    form) is not a fact name; a citation's sub-obligation proves the cited name."""
    output = subprocess.run(
        [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "--printallobs", f"{name}.tla"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600).stdout
    texts = {}
    for block in output.split("@!!BEGIN")[1:]:
        fields = dict(re.findall(r"^@!!(\w+):(.*)$", block, re.MULTILINE))
        if fields.get("type") != "obligation" or int(fields["loc"].split(":")[0]) != line:
            continue
        text = re.search(r"^@!!obl:(.*?)^@!!END", block + "@!!END", re.MULTILINE | re.DOTALL)
        if text:
            texts.setdefault(fields["id"], []).append(text.group(1))
    own = []
    for printed in texts.values():
        first = re.match(r"\s*ASSUME .*\nPROVE\s+(.*?)\s*$", printed[0], re.DOTALL).group(1)
        if re.fullmatch(r"<\d+>\w+|[A-Z]\w*", first.strip()):
            continue
        assume = re.match(r"\s*ASSUME (.*)\nPROVE", printed[-1], re.DOTALL).group(1)
        items = [normalized(item).rstrip(",").strip()
                 for item in re.split(r",\s*\n(?=\s*\S)", assume.strip())]
        own.append([item for item in items if not item.startswith("NEW ") and " == " not in item])
    if len(own) != 1:
        raise RuntimeError(f"{name}: expected one leaf obligation on line {line}, found {len(own)}")
    return own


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
                for facts in leaf_facts(tlapm, work, name, line):
                    if expansion not in facts:
                        raise RuntimeError(f"{name}, line {line}: <1>s is not {expansion} in {facts}")
                    other = H if expansion == SEQUENT else SEQUENT
                    if other in facts:
                        raise RuntimeError(f"{name}, line {line}: {other} is a fact in {facts}")
                message += f"; <1>s is {expansion}"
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
