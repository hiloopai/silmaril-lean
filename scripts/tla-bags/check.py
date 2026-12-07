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


def tlc_extension(jar, work, name, definition):
    """Check one definition in a module extending the fixture."""
    (work / f"{name}.tla").write_text(
        f"---- MODULE {name} ----\nEXTENDS BagsSource\nCheck == {definition}\n====\n", encoding="utf-8")
    return tlc(jar, work, name, ("Check",))


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "BagsSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted both standards and BagsSource", flush=True)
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
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.Tests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-bags-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            shutil.copyfile(FIXTURES / "BagsSource.tla", work / "BagsSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
