"""Check Neel Krishnaswami's PoolLazy revision at 93091d3d and the historical names it reuses."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

OLD = "dc3d317947fdbd82d63c40be66322a379f4c297c"
BASE = "1eb1e67f1527e94652b69e5cc936b85c4a3e0011"
NOTE = "baa0304da764748a1e5748de2b686877bfcee99d"
PIN = "93091d3d380baefbd3b15e7991c3e9470559925d"
POOL = "lean/SSA/SC/Thread/PoolLazy.lean"
DOC = Path("docs/ssa/ssa-v2")
DELTA = DOC / "delta-pool-lazy-seen.tsv"
NAMES = DOC / "pool-lazy-seen-names.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
SCRIPTS = "dd55165fc980d10d7af9ffc6695c061082d2ef35d1de053a044864dd168a8aa9"
EXPORT = "f724f16e92261c0ca3d2a8d173dfbc1ff2475799de8e65e52deb0efea42881ee"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(text):
    """The pinned file has no nested comments. Keep the nonblank lines of each declaration."""
    result = {}
    current = None
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        if not line.strip():
            continue
        match = re.match(r"^(theorem|def|structure|inductive|instance) (\S+)", line)
        if match:
            _, name = match.groups()
            if name.startswith("["):
                name = "LzSt.instSMulFinPermOfMulActionOfArgOfRetOfNominal"
            elif name in {"start", "shown"}:
                name = "LzSt." + name
            name = ("SSA." if name == "FMap.mapOn" else "SSA.SC.Pool.") + name
            if name in result:
                raise ValueError(f"Duplicate declaration {name}")
            current = result[name] = []
        elif not line[0].isspace():
            current = None
        if current is not None:
            current.append(line.rstrip())
    return result


def port_scripts():
    results = {}
    for topic in ["KrishnaswamiUnifPrefix", "KrishnaswamiPoolLazySeen"]:
        stem = Path("SSA", topic, "Thread", "PoolLazy")
        files = [Path("Silmaril", stem, "Defs.lean"), Path("Silmaril/Proofs", stem.with_suffix(".lean"))]
        text = "\n".join(p.read_text(encoding="utf-8") for p in files)
        text = text.replace("proof_", "").replace("SSA.Pool.Env 𝔸", "Env 𝔸")
        text = text.replace("SSA.SC.Pool.", "")
        for n in ["rest", "lazy"]:
            text = text.replace(f"Env.{n} M sem E G hid", f"E.{n} M sem G hid")
        results[topic] = declarations(text)
    selected = {}
    for row in NAMES.read_text(encoding="utf-8").splitlines()[1:]:
        old, new, kind = row.split("\t")
        if kind in {"rec", "projection", "ctor"}:
            continue
        if old == new:
            selected[old] = results["KrishnaswamiUnifPrefix"][old]
        else:
            selected[old] = results["KrishnaswamiPoolLazySeen"].pop(old)
    if len(selected) != 47 or results["KrishnaswamiPoolLazySeen"]:
        raise ValueError("Incomplete script inventory")
    return selected


def export(folder, mode):
    return subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true",
         "-DautoImplicit=false", "--run", AUDIT, mode, NAMES.resolve()], cwd=folder,
    )


def compare(repo, lean_dir, scripts, port):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""),
        )

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    revisions = [BASE, NOTE, PIN]
    for parent, child in zip([OLD, BASE, NOTE], revisions):
        meta = git("cat-file", "commit", child).split(b"\n\n", 1)[0]
        if re.findall(rb"^parent (.*)$", meta, re.M) != [parent.encode()]:
            raise ValueError(f"Incorrect parent of {child}")
    changed = set()
    for a, b in zip(revisions, revisions[1:]):
        changed.update(git("diff", "--name-only", a, b).decode().splitlines())
    rows = ["\t".join(["source_path"] + ["sha256_at_" + r[:8] for r in revisions])]
    for path in sorted(changed):
        rows.append("\t".join([path] + [digest(blob(r, path)) for r in revisions]))
    if rows != DELTA.read_text(encoding="utf-8").splitlines() or blob(OLD, POOL) != blob(BASE, POOL):
        raise ValueError("Wrong source delta")
    if declarations(blob(PIN, POOL).decode()) != scripts:
        raise ValueError("Different declaration scripts")

    # Rule out a different SC dependency or an unpinned local project.
    todo = [POOL, "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(PIN, path)
        if (lean_dir / path.removeprefix("lean/")).read_bytes() != data:
            raise ValueError(f"Unexpected build input {path}")
        for mod in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append("lean/" + mod.replace(".", "/") + ".lean")
    if seen & set(git("diff", "--name-only", OLD, PIN).decode().splitlines()) != {POOL}:
        raise ValueError("Imported files changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Two-toolchain structural comparison failed")
    print(f"Verified five paths, {len(seen)} build inputs and the Lean 4.34.0 export.")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("repo", nargs="?", type=Path, help="local Git store containing the four pins")
    args.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    options = args.parse_args()
    if options.lean_dir and not options.repo:
        args.error("--lean-dir requires a local Git store")
    if digest(DELTA.read_bytes()) != "6fdc30a6a468ee49d1d8e3269f76e8e4afc3327d873d05864d5d47a02167af75":
        raise ValueError("Incorrect delta manifest")
    scripts = port_scripts()
    if digest(json.dumps(scripts, sort_keys=True).encode()) != SCRIPTS:
        raise ValueError("Unexpected declaration scripts")
    port = export(".", "port")
    if digest(port) != EXPORT or export(".", "reverse") != port:
        raise ValueError("Wrong compiler export or order-dependent declarations")
    print("Compared 47 scripts and 67 signatures. Checked both import orders and 65 proof references.")
    if options.repo:
        compare(options.repo, options.lean_dir or options.repo / "lean", scripts, port)


if __name__ == "__main__":
    main()
