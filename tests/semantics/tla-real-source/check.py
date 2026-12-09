#!/usr/bin/env python3
"""Attest the pinned number modules and check exact real source denotations."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = {
    "Naturals.tla": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Integers.tla": "071da69e5eea383d361ef308ba12ecc931bf968fcea98175c3bca419bbd8cbf2",
    "Reals.tla": "33cc699c0139b39fcee903d4dde255b64a0b430291630aa4825c6dd32b2f2fa2",
}
# Each Lean gate checks the fixture module of the same name; SANY must give
# every listed definition constant level.
GATES = {
    "ExactDecimals": ("One Quarter TrailingZero LeadingZero Unequal Thousandth ExactQuotient "
                      "IntegralDecimal FractionalDividend ZeroDivisor BadDividend InReal NotInInt "
                      "IntInReal UsesInfinity"),
    "RealArithmetic": ("Sum MixedSum IntegralSum Difference Negation Product MixedProduct "
                       "IntegerArithmetic Less NotLess LessEq Greater GreaterEq MixedNegative "
                       "SumInInt BadSum BadNegation BadOrder SameNonreal RealPower "
                       "FractionalInterval PowerEquation IntegralPower IntegerPower DecimalBase "
                       "DecimalExponent ZeroExponent ZeroBase ZeroZero NegativeExponent "
                       "FractionalExponent ZeroFractional BadPower NegativeBase FractionalReciprocal "
                       "NegativeBaseReciprocal IntegralReciprocal ZeroNegative NegativeFractional "
                       "IntegerReciprocal PositiveInterval NegativeInterval EmptyFractional "
                       "EmptyReversed IntervalMember NonintegerMember IntegralBounds BadIntervalLeft "
                       "BadIntervalRight"),
    "RealInfinity": ("InfinityValue NotReal NotInt NotFinite NotZero SelfEqual Below BelowEq Above "
                     "AboveEq NotAbove NotAboveEq NotBelow NotBelowEq SelfLeq SelfGeq SelfLess "
                     "SelfGreater FiniteOrder IntegerOrder BadLeft BadRight SumInfinity NegInfinity "
                     "DiffInfinity RangeInfinity DivInfinity"),
}


def check_sany(classes, work):
    """Compare JavaCC syntax and SANY operator levels with the pinned frontend."""
    syntax = HERE.parent / "tla-parser" / "SanySyntax.java"
    levels = HERE.parent / "tla-named-functions" / "SanyLevels.java"
    subprocess.run(["javac", "-cp", classes, "-d", str(work), str(syntax), str(levels)], check=True)
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]
    for gate, constants in GATES.items():
        subprocess.run([*java, "SanySyntax", f"{gate}.tla", "accept"], cwd=HERE, check=True)
        pairs = [arg for name in constants.split() for arg in (name, "0")]
        subprocess.run([*java, "SanyLevels", f"{gate}.tla", *pairs], cwd=HERE, check=True)
        print(f"Pinned JavaCC syntax and SANY constant levels passed for {gate}", flush=True)


# Pinned TLC verdicts on `..`: the integer intervals agree with the tagged
# integer profile; TLC rejects every decimal literal and a non-integer bound.
# TLC evaluates `Infinity` by the dummy body of the pinned Reals module, an
# unbounded CHOOSE, so it gives no verdict on any use of `Infinity`.
UNBOUNDED_CHOOSE = ("TLC attempted to evaluate an unbounded CHOOSE.\n"
                    "Make sure that the expression is of form CHOOSE x \\in S: P(x).\n"
                    "line 17, col 13 to line 17, col 65 of module Reals")
TLC = {
    "TlcInterval": (0, "Model checking completed. No error has been found."),
    "TlcRealInterval": (None, "TLC can't handle real numbers.\n0.5"),
    "TlcBadInterval": (None, "Cannot cast tlc2.value.impl.BoolValue to tlc2.value.impl.IntValue"),
    "TlcInfinityOrder": (None, UNBOUNDED_CHOOSE),
    "TlcInfinitySelf": (None, UNBOUNDED_CHOOSE),
}


def check_tlc(classes, work):
    """Run the pinned TLC on the interval and Infinity probes and compare its verdicts."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    for module, (code, expected) in TLC.items():
        result = subprocess.run(
            ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(work / "states"),
             "-config", str(HERE / "tlc" / "Interval.cfg"), f"{module}.tla"],
            cwd=HERE / "tlc", capture_output=True, text=True)
        succeeded = result.returncode == 0
        if (succeeded if code is None else result.returncode != code) or expected not in result.stdout:
            raise RuntimeError(f"unexpected TLC verdict for {module}:\n{result.stdout}{result.stderr}")
        print(f"Pinned TLC verdict matched for {module}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned reference frontends")
    parser.add_argument("--sany-only", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--tlc", action="store_true", help="also run the pinned TLC probes")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if args.sany_only:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-reals-sany-") as directory:
            check_sany(staging["build_sany"](Path(directory)), Path(directory))
        return
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms",
         "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Power.Thms"],
        cwd=ROOT,
        check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-reals-") as directory:
        for name, digest in SOURCES.items():
            url = f"{staging['RAW']}/src/tla2sany/StandardModules/{name}"
            staging["download"](url, Path(directory) / name, digest)
            print(f"{name} SHA-256 {digest}", flush=True)
        for gate in GATES:
            subprocess.run(
                [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 str(HERE / f"{gate}.lean")],
                cwd=ROOT,
                env={**os.environ, "SILMARIL_TLA_REAL_FIXTURES": directory,
                     "SILMARIL_TLA_REAL_REVISION": staging["REVISION"]},
                check=True,
            )
        if args.sany or args.tlc:
            classes = staging["build_sany"](Path(directory))
            if args.sany:
                check_sany(classes, Path(directory))
            if args.tlc:
                check_tlc(classes, Path(directory))


if __name__ == "__main__":
    main()
