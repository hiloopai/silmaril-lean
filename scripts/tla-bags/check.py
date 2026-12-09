#!/usr/bin/env python3
"""Check the Bags source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Bags": "a2b668a8cf375b9ef9f2c14fdba742137ab8722ade0f41f11965c67acba76c39",
}
# Definitions that hold in the reference interpretation. The remaining
# fixture definitions exercise Lean policies outside the operators' domains.
INVARIANTS = ("TwiceTwo", "OnceOne", "Total", "Absent", "Member", "NonMember",
              "EmptyCount", "EmptyCopies", "DiffOne", "DiffTwo", "DiffThree", "DiffThreeOut",
              "DiffFour", "DiffTotal", "DiffBag", "SelfDiff", "EmptyDiff", "ZeroDiff", "DiffSub",
              "CountSub", "DomainSub", "EmptySub", "ReflSub", "LeftBag", "EmptyIsBag", "ZeroNotBag",
              "BooleanNotBag", "SumShadow", "UnionOne", "UnionTwo", "UnionThree", "UnionAbsent",
              "UnionTotal", "UnionIsBag", "UnionSum", "DuplicateUnion", "DuplicateNotSum", "EmptyUnion",
              "EmptyMemberUnion", "SingleUnion")


def tlc(jar, work, module, invariants):
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def tlc_extension(jar, work, name, definition, base="BagsSource"):
    """Check one definition in a module extending the fixture."""
    (work / f"{name}.tla").write_text(
        f"---- MODULE {name} ----\nEXTENDS {base}\nCheck == {definition}\n====\n", encoding="utf-8")
    return tlc(jar, work, name, ("Check",))


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "BagsSource", "BagOfAllSource", "BagOfAllComposeSource", "SubBagSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted both standards, BagsSource, BagOfAllSource, BagOfAllComposeSource"
          " and SubBagSource", flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "BagsSource", INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked " + ", ".join(INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    # TLC's Java override rejects a zero multiplicity. The Lean source path
    # uses the fixed BagPolicy there instead.
    (work / "BagsZero.tla").write_text(
        "---- MODULE BagsZero ----\nEXTENDS BagsSource\n"
        "Zero == ZeroCardinality = 0\n====\n", encoding="utf-8")
    result = tlc(jar, work, "BagsZero", ("Zero",))
    if result.returncode == 0 or "BagCardinality" not in result.stdout or "a bag" not in result.stdout:
        raise RuntimeError(f"TLC accepted a zero multiplicity:\n{result.stdout}")
    print("Pinned TLC rejected BagCardinality of a zero multiplicity", flush=True)
    # The pinned \sqsubseteq body requires DOMAIN B1 \subseteq DOMAIN B2, so the
    # Lean fixture proves ZeroSub. TLC's override only compares positive
    # differences and reports [e \in {1} |-> 0] \sqsubseteq EmptyBag as TRUE.
    result = tlc(jar, work, "BagsSource", ("ZeroSub",))
    if result.returncode == 0 or "The invariant of ZeroSub is equal to FALSE" not in result.stdout:
        raise RuntimeError(f"TLC did not report the zero-multiplicity subbag difference:\n{result.stdout}")
    print("Pinned TLC reported [e \\in {1} |-> 0] \\sqsubseteq EmptyBag as TRUE", flush=True)
    # TLC returns FALSE for IsABag of a non-function. The Lean fixture reaches
    # the fixed DOMAIN and collection policies instead.
    result = tlc_extension(jar, work, "BagsNonFunction", "~NonFunctionIsBag")
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for IsABag(TRUE):\n{result.stdout}")
    print("Pinned TLC evaluated IsABag(TRUE) to FALSE", flush=True)
    # TLC rejects a non-function operand of (-). The Lean fixture has no claim here.
    result = tlc_extension(jar, work, "BagsDiffNonFunction", "TRUE (-) EmptyBag = EmptyBag")
    if result.returncode == 0 or "The first argument of (-) should be a bag" not in result.stdout:
        raise RuntimeError(f"TLC accepted a non-function operand of (-):\n{result.stdout}")
    print("Pinned TLC rejected TRUE (-) EmptyBag", flush=True)
    # TLC's SetToBag override rejects Nat before \sqsubseteq runs (its message
    # names BagToSet). The Lean fixture proves InfiniteSub.
    result = tlc(jar, work, "BagsSource", ("InfiniteSub",))
    if result.returncode == 0 or "not a function with a finite domain" not in result.stdout:
        raise RuntimeError(f"TLC checked an infinite subbag operand:\n{result.stdout}")
    print("Pinned TLC rejected SetToBag(Nat) in SetToBag({1}) \\sqsubseteq SetToBag(Nat)", flush=True)
    check_bag_union(jar, work)
    check_bag_of_all(jar, work)
    check_bag_of_all_compose(jar, work)
    check_sub_bag(jar, work)


def check_bag_union(jar, work):
    """Record where TLC's BagUnion override leaves the Lean guarded domain.

    The Lean interpretation is defined on finite sets of bags and applies the
    fixed BagPolicy to every other operand. None of these TLC results is modeled.
    """
    # A singleton family is returned unchecked, so a non-bag member survives.
    result = tlc_extension(jar, work, "BagsUnionNonFunction", "NonFunctionUnion = TRUE")
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for BagUnion({{TRUE}}):\n{result.stdout}")
    print("Pinned TLC evaluated BagUnion({TRUE}) to TRUE", flush=True)
    # A zero multiplicity is added like any count. The pinned body gives the
    # same function, which is not a bag family member in the Lean contract.
    result = tlc_extension(jar, work, "BagsUnionZero", "ZeroMemberUnion = UnionA")
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for a zero-multiplicity member:\n{result.stdout}")
    print("Pinned TLC evaluated BagUnion({[e \\in {1} |-> 0], UnionA}) to UnionA", flush=True)
    # TLC rejects a non-set operand of BagUnion, and cannot enumerate the
    # infinite family {SetToBag({n}) : n \in Nat}. The pinned body leaves the
    # infinite case unspecified; the Lean fixture reaches the BagPolicy.
    for name, definition, message in (
            ("BagsUnionNonSet", "NonSetUnion = EmptyBag", "a finite enumerable set"),
            ("BagsUnionInfinite", "InfiniteUnion = EmptyBag", "non-enumerable quantifier bound")):
        result = tlc_extension(jar, work, name, definition)
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {definition}:\n{result.stdout}")
        print(f"Pinned TLC rejected {definition.split(' = ')[0]}", flush=True)
    # A finite family whose member has an infinite domain: TLC's SetToBag
    # rejects Nat first. The Lean fixture proves InfiniteMemberUnion.
    result = tlc(jar, work, "BagsSource", ("InfiniteMemberUnion",))
    if result.returncode == 0 or "not a function with a finite domain" not in result.stdout:
        raise RuntimeError(f"TLC checked an infinite member domain:\n{result.stdout}")
    print("Pinned TLC rejected SetToBag(Nat) in InfiniteMemberUnion", flush=True)


# The facts the Lean module proves about each checked BagOfAll call in
# BagOfAllSource.tla, stated as TLA+ assertions. They extend the fixture, since
# the Lean profile only admits a BagOfAll call as a definition's result.
BAG_OF_ALL_ASSERTIONS = (
    ("IdentityOk", "Identity = B"),
    ("MergeTrue", "CopiesIn(TRUE, Merge) = 1"),
    ("MergeFalse", "CopiesIn(FALSE, Merge) = 5"),
    ("MergeTotal", "BagCardinality(Merge) = 6"),
    ("MergeBag", "IsABag(Merge)"),
    ("ShiftCounts", "CopiesIn(11, Shift) = 1 /\\ CopiesIn(12, Shift) = 2 /\\ CopiesIn(13, Shift) = 3"),
    ("ShiftAbsent", "~BagIn(1, Shift)"),
    ("ShiftTotal", "BagCardinality(Shift) = 6"),
    ("NamedCounts", "CopiesIn(<<2, 2>>, Named) = 2 /\\ CopiesIn(<<3, 3>>, Named) = 3"),
    ("NamedAbsent", "~BagIn(<<1, 2>>, Named)"),
    ("CaptureCount", "CopiesIn(<<3, 0, 7>>, Capture) = 3"),
    ("CaptureAbsent", "~BagIn(<<3, 3, 7>>, Capture)"),
    ("ConstantOk", "Constant = [v \\in {7} |-> 6]"),
    ("LetBoundOk", "LetBound = [v \\in {5} |-> 6]"),
    ("StateMapOk", "StateMap = [v \\in {x} |-> 6]"),
    ("EmptyMapOk", "EmptyMap = EmptyBag"),
)


def check_bag_of_all(jar, work):
    """Check the BagOfAll calls and record where TLC's override leaves the Lean domain.

    The Lean interpretation is defined on bags with a finite domain and gives no
    value elsewhere. None of the TLC results outside that domain is modeled.
    """
    (work / "BagOfAllChecks.tla").write_text(
        "---- MODULE BagOfAllChecks ----\nEXTENDS BagOfAllSource\n"
        + "".join(f"{name} == {definition}\n" for name, definition in BAG_OF_ALL_ASSERTIONS)
        + "====\n", encoding="utf-8")
    names = tuple(name for name, _ in BAG_OF_ALL_ASSERTIONS)
    result = tlc(jar, work, "BagOfAllChecks", names)
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for BagOfAll:\n{result.stdout}")
    print("Pinned TLC checked " + ", ".join(names), flush=True)
    # TLC adds a zero multiplicity like any count, as the pinned body does. The
    # operand is not a bag, so the Lean call gives no value.
    result = tlc_extension(jar, work, "BagOfAllZero", "ZeroMember = [n \\in {1} |-> 0]", "BagOfAllSource")
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for a zero-multiplicity operand:\n{result.stdout}")
    print("Pinned TLC evaluated BagOfAll(LAMBDA n : n, [n \\in {1} |-> 0]) to [n \\in {1} |-> 0]", flush=True)
    # TLC compares values of different kinds only for equality with an error.
    # The Lean proof gives CopiesIn(1, Merge) = 0, since 1 is not a key.
    result = tlc_extension(jar, work, "BagOfAllMixedKey", "~BagIn(1, Merge)", "BagOfAllSource")
    if result.returncode == 0 or "Attempted to check equality of integer 1 with non-integer" not in result.stdout:
        raise RuntimeError(f"TLC compared 1 with Boolean keys:\n{result.stdout}")
    print("Pinned TLC rejected BagIn(1, Merge) over Boolean keys", flush=True)
    for name, definition, message in (
            ("BagOfAllNonFunction", "NonFunction = EmptyBag", "function with a finite domain"),
            ("BagOfAllInfinite", "InfiniteBag = EmptyBag", "not a function with a finite domain")):
        result = tlc_extension(jar, work, name, definition, "BagOfAllSource")
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {definition}:\n{result.stdout}")
        print(f"Pinned TLC rejected {definition.split(' = ')[0]}", flush=True)


# The values the Lean module proves, or checks structurally, for the composed
# BagOfAll uses in BagOfAllComposeSource.tla, stated as TLA+ assertions.
COMPOSE_ASSERTIONS = (
    ("CopiesFalseOk", "CopiesFalse = 5"),
    ("CopiesTrueOk", "CopiesTrue = 1"),
    ("CardOk", "Card = 6"),
    ("NestOk", "Nest = 5"),
    ("NestMapOk", "NestMap = 3"),
    ("SubOk", "Sub"),
    ("NotSubOk", "~NotSub"),
    ("CaptureOk", "Capture = 3"),
    ("LetBoundOk", "LetBound = 2"),
    ("ThroughOk", "Through = 6"),
    ("ThroughNamedOk", "ThroughNamed = 6"),
    ("IfDefinedOk", "IfDefined = 1"),
    ("BoundOk", "Bound"),
    ("StateCopiesOk", "StateCopies = 6"),
    # Outside the admitted shape: the call reads a bound variable. TLC
    # evaluates it; `compose` rejects it with `boundOperand`.
    ("BoundOperandValue", "BoundOperand"),
    ("NestedCaptureValue", "NestedCapture = [v \\in {6} |-> 6]"),
    # TLC evaluates the condition and then only the selected branch
    # (Tool.java, OPCODE_ite). `Composite.eval` gives no value for IfStrict and
    # IfSelected; `Composite.evalSelected` gives these values.
    ("IfStrictValue", "IfStrict = 0"),
    ("IfSelectedValue", "IfSelected = 3"),
    ("IfNestedValue", "IfNested = 2"),
)


def check_bag_of_all_compose(jar, work):
    """Check the composed BagOfAll uses and record where TLC leaves the Lean domain."""
    (work / "BagOfAllComposeChecks.tla").write_text(
        "---- MODULE BagOfAllComposeChecks ----\nEXTENDS BagOfAllComposeSource\n"
        + "".join(f"{name} == {definition}\n" for name, definition in COMPOSE_ASSERTIONS)
        + "====\n", encoding="utf-8")
    names = tuple(name for name, _ in COMPOSE_ASSERTIONS)
    result = tlc(jar, work, "BagOfAllComposeChecks", names)
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for composed BagOfAll:\n{result.stdout}")
    print("Pinned TLC checked " + ", ".join(names), flush=True)
    # Operands outside the guarded domain, where the Lean composite gives no value.
    for name, definition, message in (
            ("ComposeNonFunction", "NonFunction = 0", "function with a finite domain"),
            ("ComposeZero", "ZeroMember = 0", "a bag"),
            ("ComposeInfinite", "InfiniteBag = 0", "not a function with a finite domain"),
            # The fixture's cases where `Composite.evalSelected` gives no value:
            # the selected branch or the condition is outside the guarded
            # domain, or the condition is not a Boolean. This checks these
            # fixtures only, not a general correspondence.
            ("SelectedUndefined", "IfUndefined = 0", "function with a finite domain"),
            ("ConditionUndefined", "IfConditionUndefined = 0", "function with a finite domain"),
            ("ConditionNonBoolean", "IfNonBoolean = 0", "non-boolean expression")):
        result = tlc_extension(jar, work, name, definition, "BagOfAllComposeSource")
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {definition}:\n{result.stdout}")
        print(f"Pinned TLC rejected {definition.split(' = ')[0]}", flush=True)


# The facts the Lean module proves about the SubBag uses in SubBagSource.tla,
# stated as TLA+ assertions. TLC has no Java override for SubBag, so it
# evaluates the pinned RSB recursion. SubsBook states the Lean membership law
# on B as the book's definition, bounded by Biggest = 3.
SUB_BAG_ASSERTIONS = (
    ("SubsCount", "Cardinality(Subs) = 24"),
    ("SubsBook", "Subs = {S \\in UNION {[D -> 1..3] : D \\in SUBSET DOMAIN B} :"
                 " \\A k \\in DOMAIN S : S[k] <= B[k]}"),
    ("SubsBelow", "\\A S \\in Subs : IsABag(S) /\\ S \\sqsubseteq B"),
    ("EmptySubsOk", "EmptySubs = {EmptyBag}"),
    ("SingleSubsOk", "SingleSubs = {EmptyBag, [n \\in {5} |-> 1], [n \\in {5} |-> 2]}"),
    ("HasEmptyOk", "HasEmpty"),
    ("HasSelfOk", "HasSelf"),
    ("HasPartOk", "HasPart"),
    ("TooManyOk", "~TooMany"),
    ("AbsentKeyOk", "~AbsentKey"),
    ("ZeroMemberOk", "~ZeroMember"),
)

# Operands outside the Lean guarded domain, where the Lean interpretation
# applies the fixed BagPolicy. TLC evaluates the pinned body and stops:
# DOMAIN of a Boolean; RSB[B] for a zero multiplicity, since B is outside
# UNION {[S -> 1..0] : S \in SUBSET DOMAIN B} = {<< >>}; its SetToBag override
# on Nat; and r \geq s on Boolean multiplicities in Biggest.
SUB_BAG_DIFFERENCES = (
    ("SubBagNonFunction", "NonFunction = {}", "Attempted to apply the operator DOMAIN to a non-function"),
    ("SubBagZero", "ZeroBag = {}", "which is not in its domain"),
    ("SubBagInfinite", "InfiniteBag = {}", "not a function with a finite domain"),
    ("SubBagBoolean", "BooleanBag = {}", "The first argument of >= should be an integer"),
)


def check_sub_bag(jar, work):
    """Check the SubBag uses and record where TLC leaves the Lean guarded domain.

    The Lean interpretation is defined on bags with a finite domain and applies
    the fixed BagPolicy elsewhere. None of the TLC results outside that domain
    is modeled.
    """
    (work / "SubBagChecks.tla").write_text(
        "---- MODULE SubBagChecks ----\nEXTENDS SubBagSource, FiniteSets\n"
        + "".join(f"{name} == {definition}\n" for name, definition in SUB_BAG_ASSERTIONS)
        + "====\n", encoding="utf-8")
    names = tuple(name for name, _ in SUB_BAG_ASSERTIONS)
    result = tlc(jar, work, "SubBagChecks", names)
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result for SubBag:\n{result.stdout}")
    print("Pinned TLC checked " + ", ".join(names), flush=True)
    for name, definition, message in SUB_BAG_DIFFERENCES:
        result = tlc_extension(jar, work, name, definition, "SubBagSource")
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {definition}:\n{result.stdout}")
        print(f"Pinned TLC rejected {definition.split(' = ')[0]}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the Bags gate for the new reference revision")
    for name, digest in STANDARD.items():
        staging["verify"](FIXTURES / "standard" / f"{name}.tla", digest)
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.Tests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAllTests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAllComposeTests",
             "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.SubBagTests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-bags-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            for fixture in ("BagsSource", "BagOfAllSource", "BagOfAllComposeSource", "SubBagSource"):
                shutil.copyfile(FIXTURES / f"{fixture}.tla", work / f"{fixture}.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
