#!/usr/bin/env python3
"""Check parsed flexible quantification, action composition, guarantees, ENABLED, WF, SF and \\AA under INSTANCE, LiveHourClock and pinned cache theorems."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
LIVENESS = "test-model/examples/SpecifyingSystems/Liveness/"
TLCE = "src/tla2sany/StandardModules/TLCExt.tla"
TLCE_SHA256 = "6c3e7e54cf1b8a4d2d1c7a5fd088f06452edce68ec28d8be99392cc0037a5399"
COMPOSITION = HERE / "composition"
# Pinned SANY levels for every definition of the composition fixture: `\cdot`
# has level 2 whatever its operands, ENABLED lowers it to 1 and `[]` raises it to 3.
COMPOSITION_LEVELS = {
    "Set": 2, "Copy": 2, "Chain": 2, "Unicode": 2, "Left": 2, "Right": 2, "Mismatch": 2,
    "Unframed": 2, "Constant": 2, "CanChain": 1, "Spec": 3,
}
# Each control is a semantic error of the pinned SANY and a level rejection in Lean.
EXCEEDS = "The level of argument 1 exceeds the maximum level allowed by the operator."
COMPOSITION_REJECTED = {
    "CompositionTemporal": EXCEEDS,
    "CompositionPrimed": EXCEEDS,
    "CompositionUnchanged": EXCEEDS,
    "CompositionBox": "[] followed by action not of form [A]_v.",
}
# SANY accepts INSTANCE replay of `\cdot`; the Lean level checker rejects it.
COMPOSITION_REPLAY = {"Replayed": 2}
# Pinned TLC has no default action composition. Its experimental
# `tlc2.tool.impl.Tool.cdot` path is incomplete under substitution and unused here.
TLC_COMPOSITION = "The current version of TLC does not support action composition."
GUARANTEES = HERE / "guarantees"
# Pinned SANY levels: `-+->` has level 3 whatever its operands, like `~>`.
GUARANTEE_LEVELS = {
    "Env": 3, "Sys": 3, "Contract": 3, "Unicode": 3, "Initial": 3, "LeadsTo": 3,
    "Implication": 3, "Vacuous": 3, "Valid": 3, "Nested": 3,
}
GUARANTEE_ACTION = "Action used where only temporal formula or state predicate allowed."
GUARANTEE_REJECTED = {"GuaranteeAction": GUARANTEE_ACTION, "GuaranteeActionRight": GUARANTEE_ACTION}
# SANY accepts INSTANCE replay of `-+->`; the Lean level checker rejects it.
GUARANTEE_REPLAY = {"Replayed": 3}
# Pinned TLC has no `-+->` case in its liveness translation; the span is the whole guarantee.
TLC_GUARANTEE = ("TLC cannot handle the temporal formula line 6, col 13 to line 6, col 42 "
                 "of module TlcGuarantee")
ENABLED = HERE / "enabled"
# Pinned SANY levels of the ENABLED replay fixture: every replayed ENABLED is a state predicate.
ENABLED_HOST_LEVELS = {
    "Bound": 1, "Pulled": 1, "Swapped": 1, "SwapPulled": 1, "Guarded": 1, "Onto": 1,
    "OntoPulled": 1, "NestedBound": 1,
}
ENABLED_HOME_LEVELS = {
    "Split": 2, "CanSplit": 1, "Swap": 2, "CanSwap": 1, "Guard": 1, "Peek": 1, "Nested": 1,
}
# A variable replacement has level at most 1 (Specifying Systems section 17.5.5).
ENABLED_REJECTED = {"EnabledPrimed": EXCEEDS}
# Pinned TLAPS: the reference values are proved; the opposite values stay unproved.
TLAPS_ENABLED = {
    "Bound": True, "NotPulled": True, "Swapped": True, "NotSwapPulled": True, "NotGuarded": True,
    "WrongBound": False, "WrongPulled": False,
}

FAIRNESS = HERE / "fairness"
# Pinned SANY levels of the WF replay fixture: every WF is a temporal formula.
FAIRNESS_HOST_LEVELS = {"Bound": 3, "Pulled": 3, "BoundX": 3, "Onto": 3, "OntoPulled": 3}
FAIRNESS_HOME_LEVELS = {"Split": 2, "Fair": 3, "FairX": 3}
FAIRNESS_STRONG_LEVELS = {"Bound": 3}
# Pinned SANY levels of the SF replay fixture: every SF and WF is a temporal formula.
STRONG_HOST_LEVELS = {
    "Bound": 3, "Pulled": 3, "StrongGuarded": 3, "WeakGuarded": 3, "GuardedPulled": 3, "Onto": 3,
    "OntoPulled": 3,
}
STRONG_HOME_LEVELS = {"Split": 2, "Guarded": 2, "Strong": 3, "StrongGuarded": 3, "WeakGuarded": 3}
# Pinned TLC: on every behavior of a spec that allows every step, the replayed WF
# fails, WF of the pullback holds, and the subscript and onto controls agree.
# TLC cannot check a temporal `<=>`, so each equivalence is two implications.
TLC_FAIRNESS_VIOLATED = "Temporal property Bound was violated."
# Pinned TLAPS: the reference values are proved; the opposite values stay unproved.
TLAPS_FAIRNESS = {
    "BoundEnabled": True, "NotPulledEnabled": True, "WrongBoundEnabled": False,
    "WrongPulledEnabled": False, "NotBound": True, "Pulled": True, "WrongBound": False,
}
# Pinned TLC on the SF replay fixture: the replayed SF fails on every behavior and a
# behavior alternating z satisfies the replayed WF of Guarded but not its replayed SF.
TLC_STRONG_VIOLATED = {
    "TlcStrongBound": "Temporal property Bound was violated.",
    "TlcStrongSeparate": "Temporal property WeakStrong was violated.",
}
TLAPS_STRONG = {
    "NotBound": True, "Pulled": True, "WrongBound": False, "GuardedEnabled": True,
    "WrongGuardedEnabled": False, "StrongGuarded": True, "WeakGuarded": True, "Separation": True,
    "WrongWeakStrong": False,
}
HIDING = HERE / "hiding"
# Pinned SANY levels of the \AA replay fixture: every flexible quantifier is temporal.
HIDING_HOST_LEVELS = {"Bound": 3, "Distributed": 3}
HIDING_HOME_LEVELS = {"NoDelay": 3, "Body": 3}
HIDING_CAPTURED_LEVELS = {"Captured": 3}
# The captured text binds the host's own h: SANY rejects it as the Lean resolver does.
HIDING_REJECTED = {"HidingCaptured": "Multiply-defined symbol 'h'"}
# Pinned TLC has no case for temporal quantification; the span is the home \AA.
TLC_HIDING = ("TLC cannot handle the temporal formula line 9, col 12 to line 9, col 78 "
              "of module HidingHome")


def check_composition_sany(classes, work):
    """Compare the composition fixture and controls with the pinned semantic frontend."""
    oracles = [HERE / "SanyComposition.java", HERE.parent / "tla-parser" / "SanySyntax.java"]
    subprocess.run(["javac", "-cp", classes, "-d", str(work), *map(str, oracles)], check=True)
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=COMPOSITION, check=True)

    run("SanySyntax", "ActionComposition.tla", "accept")
    levels = [str(item) for pair in COMPOSITION_LEVELS.items() for item in pair]
    run("SanyComposition", "accept", "ActionComposition.tla", *levels)
    for module, message in COMPOSITION_REJECTED.items():
        run("SanyComposition", "reject", f"{module}.tla", message)
    replay = [str(item) for pair in COMPOSITION_REPLAY.items() for item in pair]
    run("SanyComposition", "accept", "CompositionHost.tla", *replay)
    print("Pinned SANY verdicts passed for the action composition fixture", flush=True)


def check_guarantees_sany(classes, work):
    """Compare the guarantee fixture and controls with the pinned semantic frontend."""
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=GUARANTEES, check=True)

    run("SanySyntax", "Guarantees.tla", "accept")
    levels = [str(item) for pair in GUARANTEE_LEVELS.items() for item in pair]
    run("SanyComposition", "accept", "Guarantees.tla", *levels)
    for module, message in GUARANTEE_REJECTED.items():
        run("SanyComposition", "reject", f"{module}.tla", message)
    replay = [str(item) for pair in GUARANTEE_REPLAY.items() for item in pair]
    run("SanyComposition", "accept", "GuaranteeHost.tla", *replay)
    print("Pinned SANY verdicts passed for the guarantee fixture", flush=True)


def check_enabled_sany(classes, work):
    """Compare the ENABLED replay fixture with the pinned semantic frontend."""
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=ENABLED, check=True)

    run("SanySyntax", "EnabledHost.tla", "accept")
    for module, levels in (("EnabledHost", ENABLED_HOST_LEVELS), ("EnabledHome", ENABLED_HOME_LEVELS)):
        run("SanyComposition", "accept", f"{module}.tla", *[str(item) for pair in levels.items() for item in pair])
    for module, message in ENABLED_REJECTED.items():
        run("SanyComposition", "reject", f"{module}.tla", message)
    print("Pinned SANY verdicts passed for the ENABLED replay fixture", flush=True)


def check_fairness_sany(classes, work):
    """Compare the WF and SF replay fixtures with the pinned semantic frontend."""
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=FAIRNESS, check=True)

    run("SanySyntax", "FairHost.tla", "accept", "FairStrongHost.tla", "accept", "StrongHost.tla", "accept")
    for module, levels in (("FairHost", FAIRNESS_HOST_LEVELS), ("FairHome", FAIRNESS_HOME_LEVELS),
                           ("FairStrongHost", FAIRNESS_STRONG_LEVELS), ("StrongHost", STRONG_HOST_LEVELS),
                           ("StrongHome", STRONG_HOME_LEVELS)):
        run("SanyComposition", "accept", f"{module}.tla", *[str(item) for pair in levels.items() for item in pair])
    print("Pinned SANY verdicts passed for the WF and SF replay fixtures", flush=True)


def check_hiding_sany(classes, work):
    """Compare the \\AA replay fixture with the pinned semantic frontend."""
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=HIDING, check=True)

    run("SanySyntax", "HidingHost.tla", "accept", "CapturedReading.tla", "accept")
    for module, levels in (("HidingHost", HIDING_HOST_LEVELS), ("HidingHome", HIDING_HOME_LEVELS),
                           ("CapturedReading", HIDING_CAPTURED_LEVELS)):
        run("SanyComposition", "accept", f"{module}.tla", *[str(item) for pair in levels.items() for item in pair])
    for module, message in HIDING_REJECTED.items():
        run("SanyComposition", "reject", f"{module}.tla", message)
    print("Pinned SANY verdicts passed for the \\AA replay fixture", flush=True)


def check_hiding_tlc(classes, work):
    """Run the pinned TLC with a replayed \\AA property."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    probe = work / "hiding-tlc"
    probe.mkdir()
    for source in (HIDING / "HidingHome.tla", *sorted((HIDING / "tlc").iterdir())):
        shutil.copy(source, probe)
    result = subprocess.run(
        ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(probe / "states"),
         "-config", "TlcHiding.cfg", "TlcHiding.tla"],
        cwd=probe, capture_output=True, text=True)
    if result.returncode == 0 or TLC_HIDING not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcHiding:\n{result.stdout}{result.stderr}")
    print("Pinned TLC rejects a replayed \\AA property", flush=True)


def check_fairness_tlc(classes, work):
    """Run the pinned TLC on the WF and SF replay properties."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    probe = work / "fairness-tlc"
    probe.mkdir()
    for source in (FAIRNESS / "FairHome.tla", FAIRNESS / "StrongHome.tla", *sorted((FAIRNESS / "tlc").iterdir())):
        shutil.copy(source, probe)

    def run(config, module="TlcFair"):
        return subprocess.run(
            ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(probe / config),
             "-config", f"{config}.cfg", f"{module}.tla"],
            cwd=probe, capture_output=True, text=True)

    result = run("TlcFair")
    if result.returncode != 0 or "No error has been found." not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcFair:\n{result.stdout}{result.stderr}")
    result = run("TlcBound")
    if result.returncode == 0 or TLC_FAIRNESS_VIOLATED not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcBound:\n{result.stdout}{result.stderr}")
    result = run("TlcStrong", "TlcStrong")
    if result.returncode != 0 or "No error has been found." not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcStrong:\n{result.stdout}{result.stderr}")
    for config, violation in TLC_STRONG_VIOLATED.items():
        result = run(config, "TlcStrong")
        if result.returncode == 0 or violation not in result.stdout:
            raise RuntimeError(f"unexpected TLC verdict for {config}:\n{result.stdout}{result.stderr}")
    print("Pinned TLC agrees with the WF and SF replay reference values", flush=True)


def check_enabled_tlc(classes, work):
    """Run the pinned TLC on the reference values of the ENABLED replay fixture."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    probe = work / "enabled-tlc"
    probe.mkdir()
    for source in (ENABLED / "EnabledHome.tla", *sorted((ENABLED / "tlc").iterdir())):
        shutil.copy(source, probe)

    def run(config):
        return subprocess.run(
            ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(probe / config),
             "-config", f"{config}.cfg", "TlcEnabled.tla"],
            cwd=probe, capture_output=True, text=True)

    result = run("TlcEnabled")
    if result.returncode != 0 or "No error has been found." not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcEnabled:\n{result.stdout}{result.stderr}")
    result = run("TlcPulled")
    if result.returncode == 0 or "Invariant Pulled is violated by the initial state" not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcPulled:\n{result.stdout}{result.stderr}")
    print("Pinned TLC agrees with the ENABLED replay reference values", flush=True)


def check_enabled_tlapm(staging, work, tlapm, archive=None):
    """Run the pinned TLAPS on the ENABLED replay theorems."""
    theorems = runpy.run_path(str(HERE.parent / "tla-instance-theorems" / "check.py"))
    if tlapm is None:
        tlapm = theorems["install_tlapm"](staging, work, archive)
    else:
        theorems["tlapm_version"](tlapm)
    probe = work / "enabled-tlaps"
    probe.mkdir()
    for source in (ENABLED / "EnabledHome.tla", ENABLED / "tlaps" / "TlapsEnabled.tla"):
        shutil.copy(source, probe)
    result = subprocess.run(
        [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-I", str(probe), "TlapsEnabled.tla"],
        cwd=probe, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    lines, closed = theorems["obligation_verdicts"](result.stdout)
    source = (probe / "TlapsEnabled.tla").read_text(encoding="utf-8").splitlines()
    for theorem, proved in TLAPS_ENABLED.items():
        # Each proof is the `BY` line that follows its theorem.
        line = next(index + 2 for index, text in enumerate(source) if text.startswith(f"THEOREM {theorem} =="))
        obligations = [identifier for identifier, at in lines.items() if at == line]
        actual = bool(obligations) and all(closed[identifier] for identifier in obligations)
        if actual != proved:
            raise RuntimeError(f"unexpected TLAPS verdict for {theorem}:\n{result.stdout}")
    print(f"Pinned TLAPS verdicts passed for {len(TLAPS_ENABLED)} ENABLED replay theorems", flush=True)
    return tlapm


def check_fairness_tlapm(staging, work, tlapm, archive=None):
    """Run the pinned TLAPS on the WF and SF replay theorems."""
    theorems = runpy.run_path(str(HERE.parent / "tla-instance-theorems" / "check.py"))
    if tlapm is None:
        tlapm = theorems["install_tlapm"](staging, work, archive)
    else:
        theorems["tlapm_version"](tlapm)
    for name, home, verdicts in (("TlapsFair", "FairHome", TLAPS_FAIRNESS),
                                 ("TlapsStrong", "StrongHome", TLAPS_STRONG)):
        probe = work / f"{name}-probe"
        probe.mkdir()
        for source in (FAIRNESS / f"{home}.tla", *sorted((FAIRNESS / "tlaps").iterdir())):
            shutil.copy(source, probe)
        result = subprocess.run(
            [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-I", str(probe), f"{name}.tla"],
            cwd=probe, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        lines, closed = theorems["obligation_verdicts"](result.stdout)
        source = (probe / f"{name}.tla").read_text(encoding="utf-8").splitlines()
        headers = [index + 1 for index, text in enumerate(source) if text.startswith("THEOREM ")]
        for theorem, proved in verdicts.items():
            # A theorem's proof spans the lines up to the next theorem or the module end.
            start = next(index + 1 for index, text in enumerate(source)
                         if text.startswith(f"THEOREM {theorem} =="))
            end = next((header for header in headers if header > start), len(source))
            obligations = [identifier for identifier, at in lines.items() if start < at < end]
            actual = bool(obligations) and all(closed[identifier] for identifier in obligations)
            if actual != proved:
                raise RuntimeError(f"unexpected TLAPS verdict for {name} {theorem}:\n{result.stdout}")
        print(f"Pinned TLAPS verdicts passed for {len(verdicts)} {name} theorems", flush=True)


def check_guarantees_tlc(classes, work):
    """Run the pinned TLC with a `-+->` property."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    result = subprocess.run(
        ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(work / "guarantee-states"),
         "-config", "TlcGuarantee.cfg", "TlcGuarantee.tla"],
        cwd=GUARANTEES / "tlc", capture_output=True, text=True)
    if result.returncode == 0 or TLC_GUARANTEE not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcGuarantee:\n{result.stdout}{result.stderr}")
    print("Pinned TLC rejects a guarantee property", flush=True)


def check_composition_tlc(classes, work):
    """Run the pinned TLC on a composed next-state relation."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    result = subprocess.run(
        ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(work / "states"),
         "-config", "TlcComposition.cfg", "TlcComposition.tla"],
        cwd=COMPOSITION / "tlc", capture_output=True, text=True)
    if result.returncode == 0 or TLC_COMPOSITION not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcComposition:\n{result.stdout}{result.stderr}")
    print("Pinned TLC rejects action composition by default", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY composition and guarantee checks")
    parser.add_argument("--tlc", action="store_true",
                        help="also run the pinned TLC composition, guarantee, ENABLED, WF, SF and \\AA replay probes")
    parser.add_argument("--tlapm", action="store_true", help="also run the pinned TLAPS ENABLED, WF and SF replay theorems")
    parser.add_argument("--tlapm-binary", type=Path,
                        help="an installed tlapm built from an accepted commit, instead of downloading it")
    parser.add_argument("--tlapm-archive", type=Path,
                        help="a local copy of an accepted TLAPS archive, instead of downloading it")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    clock = runpy.run_path(str(HERE.parent / "tla-source-acceptance" / "check.py"))
    memory = runpy.run_path(str(HERE.parent / "tla-named-functions" / "check.py"))
    if any(source["REVISION"] != REVISION for source in (staging, clock, memory)):
        raise RuntimeError("review the temporal source acceptance pins")
    files = {
        path: staging["UPSTREAM"][path]
        for path in (LIVENESS + "LiveHourClock.tla", clock["HOUR_CLOCK"])
    }
    files.update({clock["NATURALS"]: clock["NATURALS_SHA256"], TLCE: TLCE_SHA256})
    subprocess.run(
        [
            lake, "build", "--wfail",
            "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Binders.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs",
            "+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Thms",
            "+Silmaril.Logic.Temporal.TLA.StutterReduction.Thms",
            "+Mathlib.Data.Nat.Find",
        ],
        cwd=ROOT,
        check=True,
    )

    wide = os.environ.get("SILMARIL_FIXTURE_ENV") and int(os.environ.get("CHECK_JOBS", "1")) >= 8
    fixtures = ("Flexible", "ActionComposition", "Guarantees", "EnabledReplay",
                "FairnessReplay", "StrongFairnessReplay", "UniversalReplay")

    def check_clock(temporary, log):
        for path, digest in files.items():
            staging["download"](
                f"{staging['RAW']}/{path}", Path(temporary) / Path(path).name, digest
            )
        staging["run_lean"](
            lake, str(HERE / "LiveHourClock.lean"),
            SILMARIL_TLA_LIVE_CLOCK_FIXTURES=temporary, stdout=log,
        )

    def check_cache(temporary, log):
        if not wide:
            check_clock(temporary, log)
        memory["stage_write_through_cache_sources"](staging, Path(temporary))
        predicates = HERE.parent / "tla-named-functions"
        staging["run_lean"](
            lake, f"--root={predicates}", "-o", str(Path(temporary) / "CachePredicates.olean"),
            str(predicates / "CachePredicates.lean"),
            SILMARIL_TLA_VMEM_FIXTURES=temporary, stdout=log,
        )
        lean_path = os.pathsep.join(filter(None, (temporary, os.environ.get("LEAN_PATH"))))

        def replay(name, stdout, *options):
            staging["run_lean"](
                lake, *options, str(HERE / f"{name}.lean"), LEAN_PATH=lean_path,
                SILMARIL_TLA_MEMORY_FIXTURES=temporary, stdout=stdout,
            )

        replay("InstanceReplay", log, f"--root={HERE}", "-o", str(Path(temporary) / "InstanceReplay.olean"))
        # Both final readers see the completed oleans; neither writes one.
        # Keep diagnostics in order and join before removing staged inputs.
        if wide:
            with tempfile.TemporaryFile() as refinement, ThreadPoolExecutor(max_workers=1) as worker:
                job = worker.submit(replay, "WriteThroughCacheRefinement", refinement)
                replay("WriteThroughCacheEnqueue", log)
                try:
                    job.result()
                finally:
                    refinement.seek(0)
                    shutil.copyfileobj(refinement, log)
        else:
            replay("WriteThroughCacheEnqueue", log)
            replay("WriteThroughCacheRefinement", log)

    def readers(names, log=None):
        for name in names:
            staging["run_lean"](lake, str(HERE / f"{name}.lean"), stdout=log)

    def clock_and_tail(temporary, clock_log, tail_log):
        # Both staging functions write Naturals.tla. Never share their paths
        # when the clock runs alongside cache staging.
        with tempfile.TemporaryDirectory(dir=temporary) as clock_dir:
            check_clock(clock_dir, clock_log)
        readers(fixtures[4:], tail_log)

    with tempfile.TemporaryDirectory(prefix="silmaril-tla-temporal-") as temporary:
        # Wide prebuilds start three lanes: cache, clock + three readers, and
        # the first four readers. Narrow runs retain the two original lanes.
        with (
            tempfile.TemporaryFile() as tail_log,
            tempfile.TemporaryFile() as clock_log,
            tempfile.TemporaryFile() as cache_log,
        ):
            try:
                with ThreadPoolExecutor(max_workers=2 if wide else 1) as pool:
                    cache_job = pool.submit(check_cache, temporary, cache_log)
                    if wide:
                        clock_job = pool.submit(clock_and_tail, temporary, clock_log, tail_log)
                        readers(fixtures[:4])
                        clock_job.result()
                    else:
                        readers(fixtures)
                    cache_job.result()
            finally:
                for log in (tail_log, clock_log, cache_log):
                    log.seek(0)
                    shutil.copyfileobj(log, sys.stdout.buffer)
                sys.stdout.flush()
        if args.sany or args.tlc:
            classes = staging["build_sany"](Path(temporary))
            if args.sany:
                check_composition_sany(classes, Path(temporary))
                check_guarantees_sany(classes, Path(temporary))
                check_enabled_sany(classes, Path(temporary))
                check_fairness_sany(classes, Path(temporary))
                check_hiding_sany(classes, Path(temporary))
            if args.tlc:
                check_composition_tlc(classes, Path(temporary))
                check_guarantees_tlc(classes, Path(temporary))
                check_enabled_tlc(classes, Path(temporary))
                check_fairness_tlc(classes, Path(temporary))
                check_hiding_tlc(classes, Path(temporary))
        if args.tlapm or args.tlapm_binary or args.tlapm_archive:
            tlapm = check_enabled_tlapm(staging, Path(temporary), args.tlapm_binary, args.tlapm_archive)
            check_fairness_tlapm(staging, Path(temporary), tlapm)


if __name__ == "__main__":
    main()
