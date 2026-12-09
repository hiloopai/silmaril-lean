#!/usr/bin/env python3
"""Check the Sequences `\\o`/`SubSeq`, mixed `Append`/`Head`/`Tail` and mixed `SelectSeq` source
denotations, the direct `SelectSeq` adapter's Naturals stub rejection, and optionally the
pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Sequences": "f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4",
}
# Definitions that hold in the reference interpretation and in TLC.
INVARIANTS = ("Joined", "EmptyLeft", "EmptyRight", "Grouped", "Middle", "Whole", "Single",
              "EmptyFirst", "EmptyLast", "Crossed", "Adjacent", "Spanning", "StateSplit")
# TLC raises an error where the reference body gives a value (EmptyNonSequence)
# or leaves it unspecified and the Lean source path applies a fixed policy.
ERRORS = {
    "EmptyNonSequence": "The first argument of SubSeq should be a sequence, but instead it is",
    "BelowDomain": "The second argument of SubSeq must be in the domain of its first argument",
    "AboveDomain": "The third argument of SubSeq must be in the domain of its first argument",
    "NonSequence": "Evaluating an expression of the form t \\o s when s is not a sequence",
}


# A module that extends Sequences cannot redeclare its operators, either at
# top level or in a LET. The Lean resolver reports the same conflicts.
SHADOWS = {
    "ShadowTop": "SubSeq(s, m, n) == s\n",
    "ShadowLet": "Probe == LET a \\o b == a IN <<1>> \\o <<2>>\n",
}

# Qualified calls through `Q == INSTANCE Sequences`. TLC checks these invariants
# of QualifiedSource from `x = <<1, 2>>`.
QUALIFIED_INVARIANTS = ("Middle", "Joined", "Spanning", "Shadowed", "StateSplit")
# Pinned SANY rejects these qualified forms. The Lean resolver reports the same
# unknown names and arity mismatch. Pinned SANY's grammar has no infix form
# `s Q!\o t`, which it rejects as a parse error.
QUALIFIED_REJECTIONS = {
    "QualifiedLocalExport": ("P == Q!Nat\n", "Unknown operator: `Q!Nat'"),
    "QualifiedMissing": ("P == Q!Foo\n", "Unknown operator: `Q!Foo'"),
    "QualifiedArity": ("P == Q!SubSeq(<<1>>, 1)\n", "The operator Q!SubSeq requires 3 arguments"),
    "QualifiedIsolated": ("P == SubSeq(<<1>>, 1, 1)\n", "Unknown operator: `SubSeq'"),
    "QualifiedInfix": ("P == <<1>> Q!\\o <<2>>\n", "***Parse Error***"),
}


# Mixed compositions in MixedSource. TLC checks these invariants from
# `x = <<1, 2>>, y = 3`; the Lean module proves them for the stated states.
MIXED_INVARIANTS = ("Appended", "HeadSlice", "TailSlice", "SliceAppend", "Rebuilt",
                    "QualifiedHeadSlice", "QualifiedTailSlice", "AppendPrefix", "AppendLast",
                    "HeadTail", "Rotate")
# Empty operands: the Lean source path gives the fixed application policy for
# `Head` and the no-witness CASE choice for `Tail`; pinned TLC raises errors.
MIXED_ERRORS = {
    "HeadEmpty": "Attempted to apply Head to the empty sequence",
    "TailEmpty": "Attempted to apply Tail to the empty sequence",
}
# A caller's own `Head` beside `Q!Head` is accepted; redeclaring a pinned
# mixed operator while extending Sequences is not.
MIXED_SHADOWS = {
    "ShadowHead": "Head(s) == s\n",
    "ShadowAppendLet": "Probe == LET Append(a, b) == a IN 1\n",
}


# Mixed SelectSeq calls in SelectSeqSource. TLC checks these invariants from
# `x = <<1, 2>>, y = 1`; the Lean module proves the calls' values for the stated states.
SELECT_INVARIANTS = {
    "SliceSelectValue": "SliceSelect = <<30, 40>>",
    "AppendSelectValue": "AppendSelect = <<30, 40>>",
    "TailSelectValue": "TailSelect = <<30, 40, 50>>",
    "QualifiedSelectValue": "QualifiedSelect = SliceSelect",
    "EmptyWindowValue": "EmptyWindow = << >>",
    "DroppedValue": "Dropped = SelectSeq(x, LAMBDA e : e # y)",
    "WindowValue": "Window = SelectSeq(Tail(x), LAMBDA e : e # Head(x))",
}
# Outside the interpretation the Lean call is `none`; pinned TLC raises errors.
SELECT_ERRORS = {
    "NotSequence": "The first argument of SelectSeq should be a sequence",
    "NonBoolean": "should be a boolean",
}
# Pinned SANY rejects these calls; the Lean resolver reports the matching
# expected-operator, actual-arity and call-arity diagnostics.
SELECT_REJECTIONS = {
    "SelectExpressionActual": ("P == SelectSeq(<<1>>, <<TRUE>>)\n",
                               "in a position an operator is required"),
    "SelectBinaryActual": ("Two(a, b) == a = b\nP == SelectSeq(<<1>>, Two)\n",
                           "Expected arity 1 but found operator of arity 2"),
    "SelectArity": ("P == SelectSeq(<<1>>)\n", "The operator SelectSeq requires 2 arguments"),
}


# Pinned Naturals tool stubs and the empty-signature SelectSeq.check. TLC
# interprets SelectSeqStubs from `x = 0`. The Lean adapter rejects Direct, Named,
# Sum, Through and Product at their stubs rather than expanding them, so the
# DirectNotStub reading `e = 25` never arises; it keeps Equal and Headed.
STUB_INVARIANTS = {
    "EqualValue": "Equal = <<25, 25>>",
    "HeadedValue": "Headed = <<25>>",
    "DirectValue": "Direct = <<30>>",
    "DirectNotStub": "Direct # <<25>>",
    "NamedValue": "Named = Direct",
    "SumValue": "Sum = <<25>>",
    "ThroughValue": "Through = <<25>>",
    "ProductValue": "Product = <<25>>",
}
# A caller's own `>`, in a module that does not extend Naturals, is its own
# definition in TLC as in the Lean adapter.
OWN_GT_INVARIANTS = {"OwnValue": "Own = <<25>>"}
# Extending Naturals, a module cannot redeclare `>`, so `>` there is always the
# pinned operator.
STUB_SHADOW = "a > b == a = b\n"


def check_select_stubs(classes, jar, work):
    for name in ("SelectSeqStubs", "SelectSeqOwnGt"):
        result = sany(classes, work, name)
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted SelectSeqStubs and SelectSeqOwnGt", flush=True)
    (work / "StubShadow.tla").write_text(
        f"---- MODULE StubShadow ----\nEXTENDS Naturals, Sequences\n{STUB_SHADOW}====\n",
        encoding="utf-8")
    result = sany(classes, work, "StubShadow")
    if result.returncode == 0 or "already defined or declared" not in result.stdout:
        raise RuntimeError(f"SANY accepted StubShadow:\n{result.stdout}")
    print("Pinned SANY rejected the redeclaration StubShadow", flush=True)
    for base, invariants in (("SelectSeqStubs", STUB_INVARIANTS), ("SelectSeqOwnGt", OWN_GT_INVARIANTS)):
        module = f"{base}Values"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS {base}\n"
            + "".join(f"{name} == {body}\n" for name, body in invariants.items()) + "====\n",
            encoding="utf-8")
        result = tlc(jar, work, module, tuple(invariants))
        if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
            print(f"Pinned TLC checked {base} " + ", ".join(invariants), flush=True)
        else:
            raise RuntimeError(f"Unexpected TLC result for {base}:\n{result.stdout}")


def check_select_seq(classes, jar, work):
    result = sany(classes, work, "SelectSeqSource")
    if result.returncode != 0 or "Semantic processing of module SelectSeqSource" not in result.stdout:
        raise RuntimeError(f"Unexpected SANY result for SelectSeqSource:\n{result.stdout}")
    print("Pinned SANY accepted SelectSeqSource", flush=True)
    for name, (body, message) in SELECT_REJECTIONS.items():
        (work / f"{name}.tla").write_text(
            f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences\n{body}====\n", encoding="utf-8")
        result = sany(classes, work, name)
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected " + ", ".join(SELECT_REJECTIONS), flush=True)
    (work / "SelectSeqValues.tla").write_text(
        "---- MODULE SelectSeqValues ----\nEXTENDS SelectSeqSource\n"
        + "".join(f"{name} == {body}\n" for name, body in SELECT_INVARIANTS.items()) + "====\n",
        encoding="utf-8")
    result = tlc(jar, work, "SelectSeqValues", tuple(SELECT_INVARIANTS))
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked SelectSeqSource " + ", ".join(SELECT_INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result for SelectSeqSource:\n{result.stdout}")
    for name, message in SELECT_ERRORS.items():
        module = f"Select{name}"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS SelectSeqSource\n"
            f"Probe == {name} = {name}\n====\n", encoding="utf-8")
        result = tlc(jar, work, module, ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)


def check_mixed(classes, jar, work):
    (work / "MixedOwned.tla").write_text(
        "---- MODULE MixedOwned ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n"
        "Head(s) == 9\nOwn == Head(<<1>>)\nPinned == Q!Head(<<1>>)\n====\n", encoding="utf-8")
    for name in ("MixedSource", "MixedOwned"):
        result = sany(classes, work, name)
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted MixedSource and MixedOwned", flush=True)
    for name, body in MIXED_SHADOWS.items():
        (work / f"{name}.tla").write_text(
            f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences\n{body}====\n", encoding="utf-8")
        result = sany(classes, work, name)
        if result.returncode == 0 or "already defined or declared" not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected the redeclarations " + ", ".join(MIXED_SHADOWS), flush=True)
    result = tlc(jar, work, "MixedSource", MIXED_INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked MixedSource " + ", ".join(MIXED_INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result for MixedSource:\n{result.stdout}")
    for name, message in MIXED_ERRORS.items():
        module = f"Mixed{name}"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS MixedSource\n"
            f"Probe == {name} = {name}\n====\n", encoding="utf-8")
        result = tlc(jar, work, module, ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)


def sany(classes, work, name):
    return subprocess.run(
        ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
    )


def check_qualified_sany(classes, work):
    (work / "QualifiedHost.tla").write_text(
        "---- MODULE QualifiedHost ----\nEXTENDS Naturals\nLOCAL Q == INSTANCE Sequences\n"
        "Hosted == Q!SubSeq(<<1>>, 1, 1)\n====\n", encoding="utf-8")
    (work / "QualifiedOwned.tla").write_text(
        "---- MODULE QualifiedOwned ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n"
        "SubSeq(s, m, n) == 7\nOwn == SubSeq(<<1>>, 1, 1)\nPinned == Q!SubSeq(<<1>>, 1, 1)\n====\n",
        encoding="utf-8")
    for name in ("QualifiedSource", "QualifiedHost", "QualifiedOwned"):
        result = sany(classes, work, name)
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted QualifiedSource, QualifiedHost and QualifiedOwned", flush=True)
    rejections = {
        **{name: (f"---- MODULE {name} ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n{body}====\n",
                  message) for name, (body, message) in QUALIFIED_REJECTIONS.items()},
        "QualifiedExtender": ("---- MODULE QualifiedExtender ----\nEXTENDS QualifiedHost\n"
                              "P == Q!SubSeq(<<1>>, 1, 1)\n====\n", "Unknown operator: `Q!SubSeq'"),
    }
    for name, (text, message) in rejections.items():
        (work / f"{name}.tla").write_text(text, encoding="utf-8")
        result = sany(classes, work, name)
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected " + ", ".join(rejections), flush=True)


def tlc(jar, work, module, invariants):
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "SlicesSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted both standards and SlicesSource", flush=True)
    for name, body in SHADOWS.items():
        (work / f"{name}.tla").write_text(
            f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences\n{body}====\n", encoding="utf-8")
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode == 0 or "already defined or declared" not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected the redeclarations " + ", ".join(SHADOWS), flush=True)
    check_qualified_sany(classes, work)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "SlicesSource", INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked " + ", ".join(INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    result = tlc(jar, work, "QualifiedSource", QUALIFIED_INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked QualifiedSource " + ", ".join(QUALIFIED_INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result for QualifiedSource:\n{result.stdout}")
    for name, message in ERRORS.items():
        module = f"Slices{name}"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS SlicesSource\n"
            f"Probe == {name} = {name}\n====\n", encoding="utf-8")
        result = tlc(jar, work, module, ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)
    check_mixed(classes, jar, work)
    check_select_seq(classes, jar, work)
    check_select_stubs(classes, jar, work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the Sequences slice gate for the new reference revision")
    for name, digest in STANDARD.items():
        staging["verify"](FIXTURES / "standard" / f"{name}.tla", digest)
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Tests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.MixedTests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.SelectSeqTests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-sequence-slices-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            for name in ("SlicesSource", "QualifiedSource", "MixedSource", "SelectSeqSource",
                         "SelectSeqStubs", "SelectSeqOwnGt"):
                shutil.copyfile(FIXTURES / f"{name}.tla", work / f"{name}.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
