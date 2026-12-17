"""Check Neel Krishnaswami's SC backward relation at 2a3fbcd1 and the historical names it reuses."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

OLD = "93091d3d380baefbd3b15e7991c3e9470559925d"
BASE = "75aa59107120adcbee0f0e0c519e08f731ad7f66"
PIN = "2a3fbcd13e38ad185ed8acbcb285670799c42afa"
STEMS = ("PoolLazy", "PoolLazyBack", "PoolLazyBackPub", "PoolLazyBackRun")
FILES = {f"lean/SSA/SC/Thread/{stem}.lean" for stem in STEMS}
DOC = Path("docs/ssa/ssa-v2")
DELTA = DOC / "delta-pool-lazy-back.tsv"
NAMES = DOC / "pool-lazy-back-names.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
SCRIPTS = "2f7ae668ba8427b6eb73aef4b7df7175278dbf998f75c3618c5468a93d9c7dd2"
EXPORT = "aa193a6653febdbdb70c975d96abd02cbb1698086b9e1f39ac040823e948be7d"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(text):
    """The pinned modules have no nested comments. Keep the nonblank lines of each declaration."""
    result = {}
    current = None
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        if not line.strip():
            continue
        match = re.match(r"^(private theorem|theorem|abbrev|def|structure|inductive|instance) (\S+)", line)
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
    old = Path("SSA/KrishnaswamiUnifPrefix/Thread/PoolLazy")
    new = Path("SSA/KrishnaswamiPoolLazyBack/Thread")
    selected = {}
    rows = [line.split("\t") for line in NAMES.read_text(encoding="utf-8").splitlines()[1:]]
    reused = {n for _, n, p, _ in rows if n == p}
    for stem in [old, *(new / m for m in STEMS)]:
        defs = Path("Silmaril", stem, "Defs.lean")
        proof = Path("Silmaril/Proofs", stem.with_suffix(".lean"))
        text = "\n".join(p.read_text(encoding="utf-8") for p in (defs, proof) if p.exists())
        text = text.replace("proof_", "").replace("SSA.Pool.Env 𝔸", "Env 𝔸")
        text = text.replace("SSA.SC.Pool.", "").replace("Env.liberal M sem E", "E.liberal M sem")
        text = text.replace("Env.lazy M sem (E.liberal M sem fun _ => False) G",
                            "(E.liberal M sem fun _ => False).lazy M sem G")
        for n in ["rest", "lazy"]:
            text = text.replace(f"Env.{n} M sem E G hid", f"E.{n} M sem G hid")
        for name, body in declarations(text).items():
            if stem == old and name not in reused:
                continue
            if name in selected:
                raise ValueError(f"Duplicate declaration {name}")
            selected[name] = body
    expected = {n for _, n, _, k in rows if k not in {"rec", "projection", "ctor"}}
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
    rows = ["source_path\tsha256_at_75aa5910\tsha256_at_2a3fbcd1"]
    for change in git("diff", "--no-renames", "--name-status", BASE, PIN).decode().splitlines():
        status, path = change.split("\t")
        before = "-" if status == "A" else digest(blob(BASE, path))
        rows.append("\t".join([path, before, digest(blob(PIN, path))]))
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
    if seen & set(git("diff", "--name-only", OLD, BASE).decode().splitlines()):
        raise ValueError("Imported files changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Two-toolchain structural comparison failed")
    print(f"Verified nine paths, {len(seen)} build inputs and the Lean 4.34.0 export.")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("repo", nargs="?", type=Path, help="local Git store containing the three pins")
    args.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    options = args.parse_args()
    if options.lean_dir and not options.repo:
        args.error("--lean-dir requires a local Git store")
    if digest(DELTA.read_bytes()) != "4edef46124bdd6452b67e8ae2aac6202b851fe4b9451dfc80b4f8d1f4b0f8383":
        raise ValueError("Incorrect delta manifest")
    if digest(NAMES.read_bytes()) != "835432e33b2bb347709d8968fa78cba239b2340d73dd4490bbb3c998774f75da":
        raise ValueError("Incorrect name table")
    scripts = port_scripts()
    if digest(json.dumps(scripts, sort_keys=True).encode()) != SCRIPTS:
        raise ValueError("Unexpected declaration scripts")
    port = export(".", "port")
    if digest(port) != EXPORT or export(".", "reverse") != port:
        raise ValueError("Wrong compiler export or order-dependent declarations")
    print("Compared 88 scripts and 177 signatures. Checked both import orders and 51 proof references.")
    if options.repo:
        compare(options.repo, options.lean_dir or options.repo / "lean", scripts, port)


if __name__ == "__main__":
    main()
