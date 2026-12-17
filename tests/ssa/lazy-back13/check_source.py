"""Check Neel Krishnaswami's SC backward relation at 35c1ddb8 and the historical names it reuses."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

OLD = "2a3fbcd13e38ad185ed8acbcb285670799c42afa"
BASE = "e397b14c6044236510a9a9b4d65f5a143fff5a9f"
PIN = "35c1ddb8d54016a819c931eaf954b576c48e3f1d"
STEMS = ("PoolLazyBack", "PoolLazyBackAct", "PoolLazyBackBind", "PoolLazyBackHeap",
         "PoolLazyBackLem", "PoolLazyBackPub", "PoolLazyBackRun", "PoolLazyProph")
FILES = {f"lean/SSA/SC/Thread/{stem}.lean" for stem in STEMS}
DOC = Path("docs/ssa/ssa-v2")
DELTA = DOC / "delta-pool-lazy-back13.tsv"
NAMES = DOC / "pool-lazy-back13-names.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
SCRIPTS = "4a2a968ff8da1f60b6955a6724d78cd4856e10d4659053733fbb29590af1fc88"
EXPORT = "acfaf700d18b7cdba8916b1ce905b8324e089d4ad3a931af3fa702a98b073ac8"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(text):
    """The pinned modules have no nested comments. Keep the nonblank lines of each declaration."""
    result = {}
    current = None
    prefix = "SSA.SC.Pool."
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        if not line.strip():
            continue
        if line == "namespace BigJoin" or line.endswith(".BigJoin") and line.startswith("namespace "):
            prefix = "SSA.BigJoin."
        elif line == "namespace SC.Pool" or line.endswith(".SC.Pool") and line.startswith("namespace "):
            prefix = "SSA.SC.Pool."
        match = re.match(r"^(private theorem|theorem|abbrev|def|structure|inductive|instance) (\S+)", line)
        if match:
            _, name = match.groups()
            name = prefix + name
            if name in result:
                raise ValueError(f"Duplicate declaration {name}")
            current = result[name] = []
        elif not line[0].isspace():
            current = None
        if current is not None:
            current.append(line.rstrip())
    return result


def port_scripts():
    old = Path("SSA/KrishnaswamiPoolLazyBack/Thread")
    new = Path("SSA/KrishnaswamiPoolLazyBack13/Thread")
    selected = {}
    rows = [line.split("\t") for line in NAMES.read_text(encoding="utf-8").splitlines()[1:]]
    reused = {n for _, n, p, _ in rows if p.startswith("SSA.V2a3fbcd1.")}
    reused.add("SSA.SC.Pool.bk_tr_step")
    prior = [old / n for n in ("PoolLazyBack", "PoolLazyBackPub", "PoolLazyBackRun")]
    for stem in [*prior, *(new / m for m in STEMS)]:
        defs = Path("Silmaril", stem, "Defs.lean")
        proof = Path("Silmaril/Proofs", stem.with_suffix(".lean"))
        text = "\n".join(p.read_text(encoding="utf-8") for p in (defs, proof) if p.exists())
        text = text.replace("proof_", "").replace("SSA.Pool.Env 𝔸", "Env 𝔸")
        text = text.replace("SSA.SC.Pool.", "").replace("Env.liberal M sem E", "E.liberal M sem")
        text = text.replace("Env.lazy M sem (E.liberal M sem fun _ => False) G",
                            "(E.liberal M sem fun _ => False).lazy M sem G")
        for n in ["rest", "lazy"]:
            text = text.replace(f"Env.{n} M sem E G hid", f"E.{n} M sem G hid")
        # The moved BigJoin lemmas use explicit named arguments in place of dot notation.
        for n, var in (("of_image", "hy'"), ("drop_emp", "hy"), ("add_emp", "hx'")):
            text = text.replace(f"{n} (hx := {var})", f"{var}.{n}")
        for name, body in declarations(text).items():
            if stem in prior and name not in reused:
                continue
            if name in selected:
                raise ValueError(f"Duplicate declaration {name}")
            selected[name] = body
    expected = {n for _, n, _, k in rows if k not in {"rec", "projection", "ctor", "derived"}}
    expected.update(("SSA.SC.Pool.bk_tr_step", "SSA.SC.Pool.back_one"))
    if selected.keys() != expected:
        raise ValueError(f"Incomplete scripts: {selected.keys() ^ expected}")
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

    meta = git("cat-file", "commit", PIN).split(b"\n\n", 1)[0]
    if re.findall(rb"^parent (.*)$", meta, re.M) != [BASE.encode()]:
        raise ValueError("Incorrect parent")
    if git("diff", "--name-only", OLD, BASE).decode().splitlines() != ["notes/concurrent/refinement.md"]:
        raise ValueError("Unexpected intervening change")
    rows = ["source_path\tsha256_at_2a3fbcd1\tsha256_at_e397b14c\tsha256_at_35c1ddb8"]
    for change in git("diff", "--no-renames", "--name-status", BASE, PIN).decode().splitlines():
        status, path = change.split("\t")
        before = ["-" if status == "A" else digest(blob(r, path)) for r in (OLD, BASE)]
        rows.append("\t".join([path, *before, digest(blob(PIN, path))]))
    if rows != DELTA.read_text(encoding="utf-8").splitlines():
        raise ValueError("Wrong source delta")
    original = declarations("\n".join(blob(PIN, p).decode() for p in sorted(FILES)))
    if original != scripts:
        raise ValueError("Different declaration scripts")

    # Rule out a different SC dependency or an unpinned local project.
    todo = [*FILES, "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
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
    if seen & set(git("diff", "--name-only", OLD, PIN).decode().splitlines()) != FILES:
        raise ValueError("Imported files changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Two-toolchain structural comparison failed")
    print(f"Verified thirteen paths, {len(seen)} build inputs and the Lean 4.34.0 export.")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("repo", nargs="?", type=Path, help="local Git store containing the three pins")
    args.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    options = args.parse_args()
    if options.lean_dir and not options.repo:
        args.error("--lean-dir requires a local Git store")
    if digest(DELTA.read_bytes()) != "c4b5bb81947e9143a71345adb3f59987416e0da0286bfea5b7f040b52268d294":
        raise ValueError("Incorrect delta manifest")
    if digest(NAMES.read_bytes()) != "4655379396c4f9fe6f61156eb713c10ad08c59c35e23e6a84ed67d378c12fd1b":
        raise ValueError("Incorrect name table")
    scripts = port_scripts()
    if digest(json.dumps(scripts, sort_keys=True).encode()) != SCRIPTS:
        raise ValueError("Unexpected declaration scripts")
    port = export(".", "port")
    if digest(port) != EXPORT or export(".", "reverse") != port:
        raise ValueError("Wrong compiler export or order-dependent declarations")
    print(f"Compared {len(scripts)} scripts and 186 signatures. Checked both import orders and 75 proof references.")
    if options.repo:
        compare(options.repo, options.lean_dir or options.repo / "lean", scripts, port)


if __name__ == "__main__":
    main()
