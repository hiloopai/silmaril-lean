"""Check Neel Krishnaswami's SSA-v2 indices and the Silmaril clients in current.md.

Run from the repository root via `lake env python3`. The --indices check
needs only Python (and Git for an optional local checkout of the source).
"""

import argparse
import csv
import hashlib
import os
import re
import subprocess
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

GUIDE = Path("docs/ssa/ssa-v2")
PIN = "80df7eaef18731316a51ccf036a32b6eb662b033"
LEAN_TREE = "5f1180ec3dd48029f7b7350435f90ed3260acfcc"
INDICES = {
    "files": "0e931174bebbe4ee1f3f0f1455c154b1ea6c7d26e69fb4849139437e2cf4895e",
    "sections": "ea6176ae75427f6bcf23a1bf4d5b797682a473911edc0b19b60d221735764c8f",
    "declarations": "f71b8c99e3d772239c0b659ae02c9cc70148e7aad8141fa781024f523c5e14df",
}
UMBRELLA = "Silmaril.SSA.Krishnaswami.Thms"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def rows(name):
    with (GUIDE / (name + ".tsv")).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check_indices(source):
    """Check the immutable inventory and the release guide's partition of the notes."""
    notice = Path("NOTICES/KrishnaswamiSSA/README.md").read_text(encoding="utf-8")
    assert PIN in notice and LEAN_TREE in notice
    for name, digest in INDICES.items():
        assert hashlib.sha256((GUIDE / (name + ".tsv")).read_bytes()).hexdigest() == digest, name
    files = rows("files")
    paths = {r["path"] for r in files}
    assert len(files) == len(paths) == 545
    topics = {p[9:-5].replace("/", ".") for p in paths if p.startswith("lean/SSA/") and p.endswith(".lean")}
    imports = {"Silmaril.SSA.Krishnaswami." + t + ".Thms" for t in topics}
    public = Path("Silmaril/SSA/Krishnaswami/Thms.lean").read_text(encoding="utf-8")
    assert len(imports) == 495 and imports <= set(re.findall(r"^public import (\S+)", public, re.M))
    for module in imports:
        assert Path(module.replace(".", "/") + ".lean").is_file(), module

    last = defaultdict(int)
    intervals = rows("sections")
    for row in intervals:
        note = row["note"]
        assert last[note] + 1 == int(row["first"]) <= int(row["last"]), note
        last[note] = int(row["last"])
    assert {r["path"] for r in files if r["work"] == "Notes"} == {"notes/" + n + ".md" for n in last}
    assert (len(last), len(intervals), sum(last.values())) == (28, 1009, 29356)
    # Each linked heading is followed by a paragraph containing just the note keys.
    review = (GUIDE / "release.md").read_text(encoding="utf-8").split("## Claims in the 28 notes")[1]
    groups = re.findall(
        r"^### \[[^\n]+\]\(([^)]+)\)\n\n(.*?)\n\n",
        review.split("### Checks away")[0], re.M | re.S,
    )
    assert len(groups) == 6, "expected six note groups"
    expected = {"sequential", "models", "base", "parallel", "laws", "concurrency"}
    assert {link for link, _ in groups} == {f"coverage/{n}.md" for n in expected}
    keys = []
    for link, inputs in groups:
        assert (GUIDE / link).is_file(), link
        group = re.findall(r"`([^`]+)`", inputs)
        assert group, link
        keys.extend(group)
    assert sorted(keys) == sorted(last), keys
    print("Pin, 495 headers, 28 note keys and 1009 intervals OK")

    if source:
        def git(*args):
            return subprocess.check_output(["git", "-C", source, *args], encoding="utf-8")
        assert git("rev-parse", PIN + ":lean").strip() == LEAN_TREE
        assert set(git("ls-tree", "-r", "--name-only", PIN).splitlines()) == paths
        for note, count in last.items():
            lines = git("show", f"{PIN}:notes/{note}.md").splitlines()
            assert len(lines) == count, note
        print("Source Git tree, paths and note line counts OK")


def queries(module, names):
    return "module\npublic import " + module + "\n" + "".join(
        f"#check @{n}\n#print axioms {n}\n" for n in names)


def examples():
    """Use complete clients as written. Check counts to catch disappearing examples."""
    pages = [
        ("clients", 3), ("current", 3), ("acceptance", 2), ("release", 4), ("sequential-acceptance", 1),
        ("../guides/ssa-label-syntax", 1), ("../guides/ssa-region-syntax", 2), ("../guides/ssa-institution-atlas", 8),
        ("../guides/ssa-freyd-action", 1), ("../guides/mlir-ssa-recursive-captures", 3),
        ("comparisons/base-coarse-observe", 1), ("comparisons/base-root-beta", 1),
        ("comparisons/base-endpoints", 1), ("comparisons/heap-ownership", 1), ("comparisons/base-fix-beta", 1),
        ("comparisons/base-insertion", 1), ("comparisons/base-footprints", 1), ("comparisons/base-call-domain", 1),
        ("comparisons/base-address-test", 1),
        ("comparisons/revisions-dec16", 2),
        ("krishnaswami-pool-contexts", 1), ("comparisons/atomic-stage-adequacy", 1),
        ("comparisons/loop-retraction", 2), ("comparisons/atomic-visibility", 1),
        ("comparisons/loop-conversion", 1),
        ("signature-restriction", 1), ("comparisons/run-determinacy", 2),
        ("../../../Silmaril/SSA/EntryExchange/README", 1),
        ("krishnaswami-interp-erasure", 1), ("krishnaswami-pool-laws-r", 1),
        ("comparisons/signature-restriction", 1), ("comparisons/uniform-reserve", 1),
        ("comparisons/guard-transfer", 1), ("krishnaswami-run-order", 1),
        ("comparisons/uniform-swap", 1),
        ("krishnaswami-atomic-erasure", 1), ("krishnaswami-pool-orders", 1),
        ("comparisons/closed-over-plus", 1), ("comparisons/run-uniformity", 1),
        ("comparisons/run-restriction", 1), ("comparisons/ra-restriction", 1),
        ("../../../Silmaril/SSA/EntryRetractions/README", 1), ("../../../Silmaril/SSA/LabelHandoffs/README", 1),
        ("comparisons/base-extra-action", 1), ("comparisons/base-bind-beta", 1),
        ("comparisons/base-abstraction", 1), ("comparisons/base-discard-name", 1),
        ("comparisons/base-loop-naturality", 1), ("comparisons/data-implementation", 2),
        ("comparisons/powerset-flowcharts", 1), ("../guides/ssa-powerset-structural", 1),
        ("../guides/ssa-nominal-resumptions", 1), ("../guides/ssa-dead-store-premise", 1),
        ("coverage/sequential", 1), ("coverage/models", 1), ("coverage/parallel", 1), ("coverage/laws", 2),
        ("coverage/concurrency", 1),
        ("../guides/ssa-havoc-independence", 1), ("../guides/ssa-havoc-outer", 1),
        ("../../../Silmaril/Calculi/SSABridge/Reflection/README", 1),
        ("../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README", 1),
        ("../../../Silmaril/SSA/RALockRegistry/README", 1),
        ("../../../Silmaril/SSA/BaseRuleRepair/README", 1),
        ("../../../Silmaril/SSA/BaseRecordEquality/README", 1),
        ("../../../Silmaril/SSA/RecordSaturation/README", 1),
        ("../../../Silmaril/SSA/BaseInsertion/Signature/RecordTests/README", 1),
    ]
    for page, count in pages:
        text = (GUIDE / (page + ".md")).read_text(encoding="utf-8")
        blocks = re.findall(r"^```lean\n(.*?)^```$", text, re.M | re.S)
        clients = [s for s in blocks if re.search(r"^(?:public )?import ", s, re.M)]
        assert len(clients) >= count, (page, len(clients), count)
        for i, src in enumerate(clients):
            if page in ("clients", "acceptance"):
                namespace = re.search(r"^namespace (\w+)", src, re.M)[1]
                theorems = re.findall(r"^theorem (\w+)", src, re.M)
                assert theorems, page
                for name in theorems:
                    src += f"\n#print axioms {namespace}.{name}\n"
            yield f"{page}/{i}", src
    for path in [
        "tests/ssa/cas-choice/Choice.lean",
        "tests/ssa/cas-choice-typing/Choice.lean", "tests/ssa/cas-continuation/Choice.lean",
        "tests/ssa/cas-typed-context/Observations.lean", "tests/ssa/signature-restriction/Deadlocks.lean",
        "tests/ssa/base-s7/Composition.lean", "tests/ssa/base-s7/Commute.lean",
        "Silmaril/SSA/ReplaceEndpoints/Examples.lean", "Silmaril/SSA/ReplaceFailure/Examples.lean",
        "Silmaril/SSA/ThreadS7/Examples.lean", "Silmaril/SSA/BaseObservations/Examples.lean",
        "Silmaril/SSA/RecordObstruction/Examples.lean", "Silmaril/SSA/ConcurrentAudit/Tests.lean",
        "Silmaril/SSA/RecordSaturation/Examples.lean", "Silmaril/SSA/DataImplementation/Rules/Checks.lean",
    ]:
        yield path, Path(path).read_text(encoding="utf-8")


def check(item):
    key, src = item
    result = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
                            input=src, encoding="utf-8", stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(key + "\n" + result.stdout)
    deps = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
    total = len(deps) + result.stdout.count("does not depend on any axioms")
    assert total == src.count("#print axioms"), key
    for entry in deps:
        assert {a.strip() for a in entry.split(",")} <= ALLOWED, (key, entry)
    return key


def run_clients(jobs):
    names = defaultdict(list)
    api = rows("current-api")
    for row in api:
        module = row["import"]
        assert module.startswith("Silmaril.") and not module.startswith(("Silmaril.Raw.", "Silmaril.Proofs.")), module
        assert row["namespace"] and row["names"].split(), row
        names[module].extend(row["namespace"] + "." + n for n in row["names"].split())
    checks = {}
    for module, ns in names.items():
        assert ns and len(ns) == len(set(ns)), module
        checks[module] = queries(module, ns)
    pinned = [r["declaration"] for r in rows("declarations")]
    assert len(pinned) == 217
    checks["pinned declarations"] = queries(UMBRELLA, pinned)
    clients = dict(examples())
    checks.update(clients)
    counts = (sum(map(len, names.values())), len(names), len(clients))
    summary = "%d names, %d individual imports, %d worked examples" % counts
    guide = " ".join((GUIDE / "current.md").read_text(encoding="utf-8").split())
    expected = re.search(r"Expect \*\*(\d+) names, (\d+) individual imports, (\d+) worked examples", guide)
    assert expected, "missing check counts in current.md"
    n, m, k = map(int, expected.groups())
    assert counts[:2] == (n, m) and counts[2] >= k, summary
    prs = {r["test"] for r in api if r["test"].isdigit()}
    assert f"cover {len(prs)} merged proof PRs" in guide, len(prs)
    roots = set(re.findall(r"^(?:public |meta )?import (Silmaril\.\S+)", "\n".join(checks.values()), re.M))
    subprocess.run(["lake", "build", "--wfail", *["+" + m for m in sorted(roots)]], check=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for key in pool.map(check, checks.items()):
            print(key, "OK")
    print("217 pinned declaration checks")
    print(summary)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--indices", action="store_true", help="check the source inventory only")
    parser.add_argument("--source", help="also verify paths and line counts in a local source Git repository")
    args = parser.parse_args()
    check_indices(args.source)
    if not args.indices:
        run_clients(int(os.environ.get("JOBS", "1")))
