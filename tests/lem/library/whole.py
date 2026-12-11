"""Check the original library union with the supplemental Whole reader."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from check import REV, ROOT, URL, fetch, run
from coverage import driver_environment

DRIVER = Path(__file__).resolve().with_name("Whole.lean")
READER = "Silmaril.Logic.Lem.Library.Whole.Supplied"
COUNTS = {
    "hol": dict(definition=173, claim=1289, install=2410),
    "isabelle": dict(definition=172, claim=1287, install=2357),
}


def compiled_reader(work):
    """Include the Whole callbacks but keep the interpreter-only supplies out of the library."""
    def query(*targets):
        return run("lake", "-q", "--wfail", "query", "--json", *targets)

    modules = [*json.loads(query(f"+{READER}:transImports")), READER]
    objects = query(*(f"+{name}:o.export" for name in modules)).splitlines()
    if len(objects) != len(modules):
        raise SystemExit("incomplete Whole reader build")
    rsp = work / "objects.rsp"
    rsp.write_text("\n".join(json.dumps(json.loads(p), ensure_ascii=False) for p in objects), encoding="utf-8")
    lib = work / "whole.so"
    run("lake", "env", "leanc", "-shared", "-o", lib, f"@{rsp}")
    return f"--load-dynlib={lib}"


def check_report(target, paths, result):
    order, rows = result["order"], result["report"]
    if result["target"] != target or sorted(order) != paths:
        raise SystemExit(f"{target} has a different target or file inventory")
    supplies = ["unfoldr", "widths"] + (["orderedARB"] if target == "hol" else [])
    if result["supplies"] != supplies:
        raise SystemExit(f"unexpected {target} supplements: {result['supplies']}")
    expected = COUNTS[target]
    counts = Counter(row["job"] for row in rows)
    if counts != expected or len(rows) != result["jobs"]:
        raise SystemExit(f"{target} expected {expected}, received {counts} for {result['jobs']} scheduled jobs")

    indices = Counter()
    previous = -1
    declines = []
    for row in rows:
        i, j = row["fileIndex"], row["jobIndex"]
        if not (0 <= i < len(order) and i >= previous and order[i] == row["file"] and j == indices[i]):
            raise SystemExit(f"{target} invalid report position at file {i}, job {j}")
        previous = i
        indices[i] += 1
        if row["ok"] is not True:
            declines.append(f"{order[i]}:{row['line']} (job {j}, {row['job']})")
    if declines:
        raise SystemExit(f"{target} declined {len(declines)} jobs, first at {declines[0]}")
    print(f"{target} matched all {len(rows)} jobs {dict(counts)}, zero declines")


def verify(log, paths):
    with log.open(encoding="utf-8") as f:
        if json.loads(next(f))["sources"] != paths:
            raise SystemExit("unexpected source inventory")
        for target in COUNTS:
            check_report(target, paths, json.loads(next(f)))
            result = json.loads(next(f))
            if result["target"] != target or result["certificate"] is not True:
                raise SystemExit(f"{target} whole reader did not return a certificate")
            print(f"{target} readBuild? returned a certificate")
        if f.read():
            raise SystemExit("unexpected extra output")


def revision():
    if run("git", "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("expected a clean tracked Silmaril checkout")
    return run("git", "rev-parse", "HEAD", text=True).strip()


def replay(work, remote, log):
    if log.exists():
        raise SystemExit(f"output already exists: {log}")
    commit = revision()
    src = fetch(work, remote)
    paths = run("git", "ls-files", "library/*.lem", cwd=src, text=True).splitlines()
    # Upstream rejects this file. Do not pass it to the parser or linker.
    paths.remove("library/transform.lem")
    if len(paths) != 29 or paths != sorted(set(paths)):
        raise SystemExit("expected the 29 original released libraries")
    for path in paths:
        if (src / path).read_bytes() != run("git", "show", f"{REV}:{path}", cwd=src):
            raise SystemExit(f"checkout changed the bytes of {path}")

    print(f"Silmaril {commit}, Lem {REV}, {len(paths)} original files", flush=True)
    env = driver_environment(work, coverage=True)
    cmd = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
           compiled_reader(work), "--run", DRIVER, src, *paths]
    with log.open("x", encoding="utf-8") as f:
        print(json.dumps(dict(silmaril=commit, lem=REV, sources=paths,
                              driver=sha256(DRIVER.read_bytes()).hexdigest())), file=f, flush=True)
        subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, check=True)
    if commit != revision():
        raise SystemExit("Silmaril revision changed during replay")
    verify(log, paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("remote", nargs="?", default=URL, help="Lem repository URL or absolute local path")
    parser.add_argument("--out", type=Path, help="Keep the input inventory, per-job rows and certificate flags as JSONL")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        replay(work, args.remote, args.out or work / "result.jsonl")
