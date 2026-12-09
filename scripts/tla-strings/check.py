#!/usr/bin/env python3
"""Check the STRING = Seq(Char) source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/Strings/Fixtures"
SEQUENCE_FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/StringSequences/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"

# Definitions of StringsSource that hold in the reference interpretation with
# the book's ASCII repertoire and in TLC.
AGREED = ("EscapedIn", "EmptyIn", "RawTabEscape", "Unequal", "CaseUnequal", "EmptyUnequal",
          "QuoteUnequal", "FieldKey")
# Decoded lengths, through TLC's string override of the Sequences `Len`.
LENGTHS = "Len(Escaped) = 13 /\\ Len(Empty) = 0 /\\ Len(RawTab) = 3 /\\ Len(Wide) = 1"
# TLC's STRING contains every Java string. The Lean bridge uses the book's
# repertoire, where both are FALSE.
TLC_REPERTOIRE = ("OutsideIn", "WideIn")
# TLC strings are their own kind. The reference values are TRUE in Lean.
TLC_ERRORS = {
    "EmptyTuple": "Attempted to check equality of string \"\" with non-string",
    "IntegerTuple": "Attempted to check equality of string \"ab\" with non-string",
    "TupleIn": "is an element of STRING",
}
# Further string-as-function probes. They are not part of the Lean fixture.
TLC_FUNCTION_ERRORS = {
    "Applied": ("\"abc\"[1] = \"abc\"[1]", "A non-function (a string) was applied as a function"),
    "Domain": ("DOMAIN \"abc\" = 1..3", "Attempted to apply the operator DOMAIN to a non-function"),
    "Headed": ("Head(\"ab\") = Head(\"ab\")", "The argument of Head should be a sequence"),
}
# Definitions of StringSequencesSource (pinned Len, \o and SubSeq on string
# literals) that are TRUE in the reference with the book's repertoire and in TLC.
SEQUENCE_AGREED = ("LenEscaped", "LenEmpty", "EscapedRightUnit", "EmptyLeftUnit", "Joined",
                   "JoinedLen", "JoinedIn", "Middle", "EmptySlice", "SliceIn", "Adjacent",
                   "FieldKey", "WideLen")
# TLC's STRING contains "Hi!"; the reference value is FALSE.
SEQUENCE_TLC_REPERTOIRE = ("OutsideJoined",)
# TLC's Len counts UTF-16 code units; the reference counts characters and is TRUE.
SEQUENCE_TLC_FALSE = {"AstralLen": "Len(\"\U0001F600\") = 2"}
# TLC's string overrides reject these operands. The reference evaluates the
# pinned bodies (book model only).
SEQUENCE_TLC_ERRORS = {
    "MixedJoined": "Evaluating an expression of the form t \\o s when s is not a string",
    "TupleJoined": "Evaluating an expression of the form t \\o s when s is not a sequence",
    "BelowDomain": "The second argument of SubSeq must be in the domain of its first argument",
    "AboveDomain": "The third argument of SubSeq must be in the domain of its first argument",
    "NonSequence": "Evaluating an expression of the form t \\o s when s is not a string",
}
# The Lean lexer rejects the same literals.
SANY_LEXICAL = {
    "EscapeQ": "P == \"a\\qb\"\n",
    "EscapeB": "P == \"a\\bb\"\n",
    "EscapeQuote": "P == \"a\\'b\"\n",
    "EscapeUnicode": "P == \"a\\u0041\"\n",
    "LineBreak": "P == \"a\nb\"\n",
}


def sany(classes, work, name):
    return subprocess.run(
        ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
    )


def tlc(jar, work, module, body, invariants):
    (work / f"{module}.tla").write_text(
        f"---- MODULE {module} ----\n{body}VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        encoding="utf-8")
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def passes(result):
    return result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    result = sany(classes, work, "StringsSource")
    if result.returncode != 0 or "Semantic processing of module StringsSource" not in result.stdout:
        raise RuntimeError(f"Unexpected SANY result for StringsSource:\n{result.stdout}")
    print("Pinned SANY accepted StringsSource", flush=True)
    for name, body in SANY_LEXICAL.items():
        (work / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{body}====\n", encoding="utf-8")
        result = sany(classes, work, name)
        if result.returncode == 0 or f"Could not parse module {name}" not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected " + ", ".join(SANY_LEXICAL), flush=True)
    (work / "Shadow.tla").write_text(
        "---- MODULE Shadow ----\nSTRING == {}\nP == \"a\" \\in STRING\n====\n", encoding="utf-8")
    result = sany(classes, work, "Shadow")
    if result.returncode == 0 or "Symbol STRING is a built-in operator, and cannot be redefined" not in result.stdout:
        raise RuntimeError(f"SANY accepted a STRING redefinition:\n{result.stdout}")
    print("Pinned SANY rejected a STRING redefinition", flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "StringsAgreed", "EXTENDS StringsSource\n", AGREED)
    if not passes(result):
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    print("Pinned TLC checked " + ", ".join(AGREED), flush=True)
    result = tlc(jar, work, "StringsLengths",
                 f"EXTENDS StringsSource, Sequences\nLengths == {LENGTHS}\n", ("Lengths",))
    if not passes(result):
        raise RuntimeError(f"Unexpected TLC length result:\n{result.stdout}")
    print("Pinned TLC checked " + LENGTHS, flush=True)
    result = tlc(jar, work, "StringsRepertoire", "EXTENDS StringsSource\n", TLC_REPERTOIRE)
    if not passes(result):
        raise RuntimeError(f"Unexpected TLC repertoire result:\n{result.stdout}")
    print("Pinned TLC accepted " + ", ".join(TLC_REPERTOIRE) + " (outside the book repertoire)",
          flush=True)
    for name, message in TLC_ERRORS.items():
        result = tlc(jar, work, f"Strings{name}", "EXTENDS StringsSource\n", (name,))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)
    for name, (probe, message) in TLC_FUNCTION_ERRORS.items():
        result = tlc(jar, work, f"Strings{name}", f"EXTENDS Naturals, Sequences\nProbe == {probe}\n", ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {probe} ({message})", flush=True)
    check_sequences(classes, jar, work)


def check_sequences(classes, jar, work):
    result = sany(classes, work, "StringSequencesSource")
    if result.returncode != 0 or "Semantic processing of module StringSequencesSource" not in result.stdout:
        raise RuntimeError(f"Unexpected SANY result for StringSequencesSource:\n{result.stdout}")
    print("Pinned SANY accepted StringSequencesSource", flush=True)
    result = tlc(jar, work, "StringSequencesAgreed", "EXTENDS StringSequencesSource\n", SEQUENCE_AGREED)
    if not passes(result):
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    print("Pinned TLC checked " + ", ".join(SEQUENCE_AGREED), flush=True)
    result = tlc(jar, work, "StringSequencesRepertoire", "EXTENDS StringSequencesSource\n",
                 SEQUENCE_TLC_REPERTOIRE)
    if not passes(result):
        raise RuntimeError(f"Unexpected TLC repertoire result:\n{result.stdout}")
    print("Pinned TLC accepted " + ", ".join(SEQUENCE_TLC_REPERTOIRE) + " (outside the book repertoire)",
          flush=True)
    for name, probe in SEQUENCE_TLC_FALSE.items():
        result = tlc(jar, work, f"StringSequences{name}", "EXTENDS StringSequencesSource\n", (name,))
        if result.returncode == 0 or f"The invariant of {name} is equal to FALSE" not in result.stdout:
            raise RuntimeError(f"TLC did not refute {name}:\n{result.stdout}")
        result = tlc(jar, work, f"StringSequences{name}Java",
                     f"EXTENDS StringSequencesSource\nProbe == {probe}\n", ("Probe",))
        if not passes(result):
            raise RuntimeError(f"Unexpected TLC result for {probe}:\n{result.stdout}")
        print(f"Pinned TLC refuted {name} and checked {probe} (UTF-16 length)", flush=True)
    for name, message in SEQUENCE_TLC_ERRORS.items():
        result = tlc(jar, work, f"StringSequences{name}",
                     f"EXTENDS StringSequencesSource\nProbe == {name} = {name}\n", ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the Strings gate for the new reference revision")
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Strings.Tests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Tests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-strings-") as directory:
            work = Path(directory)
            shutil.copyfile(FIXTURES / "StringsSource.tla", work / "StringsSource.tla")
            shutil.copyfile(SEQUENCE_FIXTURES / "StringSequencesSource.tla",
                            work / "StringSequencesSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
