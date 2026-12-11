#!/usr/bin/env python3
"""Compare imported instance theorems with pinned SANY and TLAPS.

The Lean verdicts are the `#guard`s and kernel equations in
`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples`, which
this script builds. `--sany` checks that the pinned SANY frontend accepts the
same library and host modules, with constant level for the replayed members.
`--tlapm` runs the pinned TLAPS on host theorems that cite the imported fact
and compares each theorem's verdict. The citation hosts mirror the parsed host
proofs of `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples`,
which this script also builds.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
# `1.6.0-pre` is a rolling pre-release: upstream deletes and re-uploads its assets on
# every push to tlapm main, so this URL is not immutable. Only the archives below are
# accepted, by SHA-256; each maps to the tlapm commit `tlapm --version` must print.
# Both reproduce every TLAPS verdict this script and tla-temporal-source compare.
# Provenance: docs/projects/logic/tla-instance-theorems.md#pinned-tools.
TLAPM_URL = ("https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/"
             "tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz")
TLAPM_ARCHIVES = {
    # Built from f0757214c0dc34f8a5ad952481c294853738c09d; replaced upstream on 2026-12-05.
    "48bf961665547bb6789b73a494a5b1d692003c59cce3a8a8ee0e5171c59e1314": "f075721",
    # Built from 290e5f01c849f285b2ef9d6e119545dec750b76f (release asset 837383240,
    # uploaded 2026-12-05T16:30:36Z); GitHub records the same digest for the asset.
    "9483aa49a31973412c742c7a5db6797c6aede77fef1ddf30bdb8e7f6aba1b16a": "290e5f0",
}

LIBRARIES = {
    "ImportLib": "CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero",
    "ImportMid": "CONSTANT e\nK == INSTANCE ImportLib WITH c <- e",
    # An opaque operator, so a backend cannot prove the goal without the import.
    "ImportOp": "CONSTANT c, P(_)\nASSUME Holds == P(c)\nTHEOREM Lifted == P(c) /\\ P(c) BY Holds",
    # A goal that is not its premise, proved by HAVE.
    "ImportImp": "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0\n"
                 "<1> HAVE k = 1\n<1> QED BY ONLY NonZero",
}

# Each host: module body, SANY levels of selected definitions, and TLAPS
# verdicts by theorem name (True: every obligation proved).
HOSTS = [
    ("Host",
     "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- d\n"
     "Premise == d # 0\nGoal == d # 0\nWrongPremise == d # 1\nOther == e # 0\n"
     "ReplayedPremise == I!NonZero\nReplayedGoal == I!T",
     "Premise=0,Goal=0,ReplayedPremise=0,ReplayedGoal=0", {}),
    ("TheoremHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Conditional == ASSUME d # 0 PROVE d # 0 BY I!T\n"
     "THEOREM Implication == d # 0 => d # 0 BY I!T\n"
     "THEOREM Unconditional == d # 0 BY I!T\n"
     "THEOREM UnconditionalOnly == d # 0 BY ONLY I!T\n"
     "THEOREM NoCitation == d # 0 OBVIOUS",
     "",
     {"Conditional": True, "Implication": True, "Unconditional": False,
      "UnconditionalOnly": False, "NoCitation": False}),
    # Citing the instantiated assumption adds an obligation for it, which fails.
    # It has its own module: tlapm treats that obligation as trivial when an
    # earlier theorem of the module, even a failed one, states the same formula.
    ("AssumptionHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM ViaAssumption == d # 0 BY I!NonZero",
     "", {"ViaAssumption": False}),
    ("OperatorHost",
     "CONSTANT d, Q(_)\nL == INSTANCE ImportOp WITH c <- d, P <- Q\n"
     "THEOREM WithPremise == ASSUME Q(d) PROVE Q(d) /\\ Q(d) BY L!Lifted\n"
     "THEOREM NoPremise == Q(d) /\\ Q(d) BY L!Lifted\n"
     "THEOREM NoPremiseOnly == Q(d) /\\ Q(d) BY ONLY L!Lifted\n"
     "THEOREM ChangedReplacement == ASSUME NEW z, Q(d) PROVE Q(z) /\\ Q(z) BY L!Lifted",
     "",
     {"WithPremise": True, "NoPremise": False, "NoPremiseOnly": False,
      "ChangedReplacement": False}),
    ("NestedHost",
     "CONSTANT d\nH == INSTANCE ImportMid WITH e <- d\nPremise == d # 0\nGoal == d # 0\n"
     "Replayed == H!K!T\n"
     "THEOREM NestedConditional == ASSUME d # 0 PROVE d # 0 BY H!K!T\n"
     "THEOREM NestedUnconditional == d # 0 BY H!K!T",
     "Replayed=0",
     {"NestedConditional": True, "NestedUnconditional": False}),
    # Host proofs of the InstanceCitations regressions. A theorem expected to fail
    # has its own module, for the reason given at AssumptionHost.
    ("CitationHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\n"
     "THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H\n"
     "THEOREM Cited == d # 0 BY ONLY I!T, HostFact",
     "", {"Good": True, "Cited": True}),
    # TLA+2 §7.4.1: the hypothesis of a named theorem is not usable, and ONLY
    # drops usable facts. tlapm uses it without ONLY (Conditional above).
    ("RequestedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Requested == ASSUME d # 0 PROVE d # 0 BY ONLY I!T",
     "", {"Requested": False}),
    ("UncitedHypothesisHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Uncited == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T",
     "", {"Uncited": False}),
    ("ScopedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\nUSE HostFact\n"
     "THEOREM Scoped == d # 0 BY ONLY I!T",
     "", {"Scoped": False}),
    ("UsedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\nUSE HostFact\n"
     "THEOREM Used == d # 0 BY I!T",
     "", {"Used": True}),
    ("LiftedHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM Lifted == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, Lifted!H",
     "", {"Lifted": True}),
    ("LiftedCitationOnlyHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM CitationOnly == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp",
     "", {"CitationOnly": False}),
    ("LiftedWrongPremiseHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM WrongPremise == ASSUME H :: j # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, WrongPremise!H",
     "", {"WrongPremise": False}),
    ("NestedCitationHost",
     "CONSTANT d\nH == INSTANCE ImportMid WITH e <- d\n"
     "THEOREM Nested == ASSUME A :: d # 0 PROVE d # 0 BY ONLY H!K!T, Nested!A",
     "", {"Nested": True}),
    # Instantiation alone yields no obligation.
    ("InstanceOnly", "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d", "", {}),
]

# Temporal invariant proofs whose initial leaf cites `I!Imp`. They mirror the
# hosts of `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Examples`,
# which this script also builds. SANY reads them as written. TLAPS reads them
# with `EXTENDS TLAPS` and `PTL` in QED, which the Lean profile does not parse;
# the step leaves are compared by source line, and QED once with PTL.
TEMPORAL_BASE = (
    "CONSTANTS d, j\nVARIABLE x\nASSUME Fact == d # 0\nASSUME Other == j # 0\n"
    "I == INSTANCE ImportImp WITH c <- d, k <- j\n"
    "Init == x = j\nInv == x = 1 => d # 0\nNext == x' = x\nSpec ==\n  /\\ Init\n  /\\ [][Next]_x\n"
    "THEOREM Safety == Spec => []Inv\n"
    "<1>1. Init => Inv\n  BY ONLY I!Imp, Fact DEF Init, Inv\n"
    "<1>2. Inv /\\ [Next]_x => Inv'\n  BY DEF Inv, Next\n"
    "<1>3. QED BY <1>1, <1>2 DEF Spec")


def temporal(*edits):
    body = TEMPORAL_BASE
    for old, new in edits:
        if body.count(old) != 1:
            raise RuntimeError(f"expected one occurrence of {old!r}")
        body = body.replace(old, new)
    return body


# Each host: module body, the Lean verdict of the leaf <1>1 as recorded in the
# Examples module (a note for readers, not compared here), and TLAPS verdicts by
# step (True: every obligation of that step's leaf proved).
TEMPORAL_HOSTS = [
    ("TemporalCited", temporal(), "certified", {"<1>1.": True, "<1>2.": True, "<1>3.": True}),
    ("TemporalCitedNoOnly", temporal(("BY ONLY I!Imp, Fact", "BY I!Imp, Fact")), "certified",
     {"<1>1.": True}),
    ("TemporalUncited", temporal(("BY ONLY I!Imp, Fact", "BY ONLY I!Imp")), "undischarged",
     {"<1>1.": False}),
    ("TemporalWrongFact", temporal(("BY ONLY I!Imp, Fact", "BY ONLY I!Imp, Other")), "undischarged",
     {"<1>1.": False}),
    # TLAPS proves these from `Fact` alone; the Lean bridge needs the import.
    ("TemporalFactOnly", temporal(("BY ONLY I!Imp, Fact", "BY ONLY Fact")), "citations",
     {"<1>1.": True}),
    ("TemporalSwapped", temporal(("c <- d, k <- j", "c <- j, k <- d")), "undischarged",
     {"<1>1.": True}),
    # The reading accepts the changed leaf; the kernel shows that the imported goal
    # does not give it, and TLAPS fails it.
    ("TemporalChangedGoal", temporal(("Inv == x = 1 => d # 0", "Inv == x = 1 => d # 1")),
     "not established", {"<1>1.": False}),
    ("TemporalOmitted", temporal(("  BY ONLY I!Imp, Fact DEF Init, Inv\n", "  PROOF OMITTED\n")),
     "notLeaf", {}),
]


def tlaps_body(body):
    return "EXTENDS TLAPS\n" + body.replace("QED BY <1>1, <1>2 DEF Spec", "QED BY <1>1, <1>2, PTL DEF Spec")


def stage(directory):
    temporal_hosts = {name: body for name, body, _, _ in TEMPORAL_HOSTS}
    for name, body in {**LIBRARIES, **{name: body for name, body, _, _ in HOSTS},
                       **temporal_hosts}.items():
        (directory / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{body}\n====\n",
                                               encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    for name in [*LIBRARIES, *(name for name, _, _, _ in HOSTS),
                 *(name for name, _, _, _ in TEMPORAL_HOSTS)]:
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        accepted = result.returncode == 0 and f"Semantic processing of module {name}" in result.stdout
        if not accepted or "Warnings" in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    levels = HERE.parent / "tla-named-functions" / "SanyLevels.java"
    subprocess.run(["javac", "-cp", classes, "-d", str(work), str(levels)], check=True)
    for name, _, verdict, _ in HOSTS:
        if not verdict:
            continue
        checks = [part for entry in verdict.split(",") for part in entry.split("=")]
        subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                        f"{name}.tla", *checks], cwd=work, check=True, timeout=30)
    print(f"Pinned SANY accepted {len(LIBRARIES) + len(HOSTS) + len(TEMPORAL_HOSTS)} modules "
          "with the expected levels", flush=True)


def tlapm_unavailable(reason):
    known = "\n".join(f"  {digest} (tlapm {commit})" for digest, commit in TLAPM_ARCHIVES.items())
    return RuntimeError(
        f"{reason}\nThe pinned TLAPS archive is unavailable, so the TLAPS comparison cannot run. "
        f"{TLAPM_URL} is a rolling pre-release that upstream replaces on every push. "
        f"Pass --tlapm-archive with a local copy of one of these x86-64 Linux archives:\n{known}\n"
        "or --tlapm-binary with a tlapm built from one of those commits. To admit a new archive, "
        "compare every TLAPS verdict and record its provenance as in "
        "docs/projects/logic/tla-instance-theorems.md#pinned-tools.")


def tlapm_version(tlapm):
    """Fail unless `tlapm --version` names a commit of an accepted archive."""
    version = subprocess.run([str(tlapm), "--version"], text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=60).stdout.strip()
    if version not in TLAPM_ARCHIVES.values():
        raise tlapm_unavailable(f"{tlapm} reports version {version!r}, not an accepted tlapm commit.")
    return tlapm


def install_tlapm(staging, work, archive=None):
    """Install an accepted TLAPS archive: `archive`, or else a download of the rolling asset.

    The archive is checked against `TLAPM_ARCHIVES` before it is extracted or run."""
    if archive is None:
        archive = work / "tlapm.tar.gz"
        try:
            with urlopen(TLAPM_URL, timeout=60) as response, archive.open("wb") as destination:
                shutil.copyfileobj(response, destination)
        except OSError as error:
            raise tlapm_unavailable(f"Downloading {TLAPM_URL} failed: {error}") from error
    with Path(archive).open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest not in TLAPM_ARCHIVES:
        if archive == work / "tlapm.tar.gz":
            archive.unlink()
        raise tlapm_unavailable(f"{archive} has SHA-256 {digest}, which is not an accepted archive.")
    with tarfile.open(archive) as source:
        source.extractall(work / "tlapm-install", filter="data")
    return tlapm_version(next((work / "tlapm-install").glob("**/bin/tlapm")))


def obligation_verdicts(output):
    """Map each obligation to its source line and to whether some prover closed it."""
    lines, closed = {}, {}
    for block in output.split("@!!BEGIN")[1:]:
        fields = dict(re.findall(r"^@!!(\w+):(.*)$", block, re.MULTILINE))
        if fields.get("type") != "obligation":
            continue
        identifier = fields["id"]
        lines[identifier] = int(fields["loc"].split(":")[0])
        status = fields.get("status", "")
        closed[identifier] = closed.get(identifier, False) or status in ("proved", "trivial")
    return lines, closed


def check_tlapm(staging, work, tlapm, archive=None):
    tlapm = install_tlapm(staging, work, archive) if tlapm is None else tlapm_version(tlapm)
    for name, body, _, expected in HOSTS:
        result = subprocess.run(
            [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-I", str(work),
             f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
        )
        lines, closed = obligation_verdicts(result.stdout)
        if not expected:
            if lines:
                raise RuntimeError(f"TLAPS generated obligations for {name}:\n{result.stdout}")
            continue
        source_lines = f"---- MODULE {name} ----\n{body}\n====\n".splitlines()
        for theorem, proved in expected.items():
            line = next(index + 1 for index, text in enumerate(source_lines)
                        if text.startswith(f"THEOREM {theorem} =="))
            obligations = [identifier for identifier, at in lines.items() if at == line]
            actual = bool(obligations) and all(closed[identifier] for identifier in obligations)
            if actual != proved:
                raise RuntimeError(f"Unexpected TLAPS verdict for {name}!{theorem}:\n{result.stdout}")
    print(f"Pinned TLAPS verdicts passed for {sum(len(h[3]) for h in HOSTS)} theorems", flush=True)
    temporal_dir = work / "temporal"
    temporal_dir.mkdir(exist_ok=True)
    for name in LIBRARIES:
        shutil.copy(work / f"{name}.tla", temporal_dir / f"{name}.tla")
    checked = 0
    for name, body, _, expected in TEMPORAL_HOSTS:
        source = f"---- MODULE {name} ----\n{tlaps_body(body)}\n====\n"
        (temporal_dir / f"{name}.tla").write_text(source, encoding="utf-8")
        result = subprocess.run(
            [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-I", str(temporal_dir),
             f"{name}.tla"],
            cwd=temporal_dir, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
        )
        lines, closed = obligation_verdicts(result.stdout)
        for step, proved in expected.items():
            line = next(index + 1 for index, text in enumerate(source.splitlines())
                        if text.startswith(step))
            # A step's leaf obligations are reported at its `BY` line, after the step.
            obligations = [identifier for identifier, at in lines.items() if at in (line, line + 1)]
            actual = bool(obligations) and all(closed[identifier] for identifier in obligations)
            if actual != proved:
                raise RuntimeError(f"Unexpected TLAPS verdict for {name} {step}:\n{result.stdout}")
            checked += 1
    print(f"Pinned TLAPS verdicts passed for {checked} temporal proof leaves", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY frontend")
    parser.add_argument("--tlapm", action="store_true", help="also run the pinned TLAPS")
    parser.add_argument("--tlapm-binary", type=Path,
                        help="an installed tlapm built from an accepted commit, instead of downloading it")
    parser.add_argument("--tlapm-archive", type=Path,
                        help="a local copy of an accepted TLAPS archive, instead of downloading it")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the instance theorem cases after the SANY revision changes")
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Examples"],
        cwd=ROOT, check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-instance-theorems-") as temporary:
        work = Path(temporary)
        stage(work)
        if args.sany:
            check_sany(staging, work)
        if args.tlapm or args.tlapm_binary or args.tlapm_archive:
            check_tlapm(staging, work, args.tlapm_binary, args.tlapm_archive)
            shutil.rmtree(work / "tlapm-install", ignore_errors=True)


if __name__ == "__main__":
    main()
