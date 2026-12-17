"""Check Neel Krishnaswami's SC backward relation at 4648594c and the historical names it reuses."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

BASE = "35c1ddb8d54016a819c931eaf954b576c48e3f1d"
PIN = "4648594c6300d96144a76f874f32d20dd76526cc"
STEMS = ("PoolLazyBack", "PoolLazyBackAct", "PoolLazyBackBind", "PoolLazyBackHeap",
         "PoolLazyBackLem", "PoolLazyBackPub", "PoolLazyBackRun", "PoolLazyProph")
FILES = {f"lean/SSA/SC/Thread/{stem}.lean" for stem in STEMS}
DOC = Path("docs/ssa/ssa-v2")
DELTA = DOC / "delta-pool-lazy-inv.tsv"
NAMES = DOC / "pool-lazy-inv-names.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
SCRIPTS = "47d9a1aa59aa8ec45470ced296f3904cc9100829379e1a5ce158e0661099c54b"
EXPORT = "0b653eafc54baf0fcee00f7854ed67e5bd4165c800c0033cf5f6d6ed1fed9ae3"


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
    previous = Path("SSA/KrishnaswamiPoolLazyBack13/Thread")
    new = Path("SSA/KrishnaswamiPoolLazyInv/Thread")
    selected = {}
    rows = [line.split("\t") for line in NAMES.read_text(encoding="utf-8").splitlines()[1:]]
    owners = {n: p.split(".")[1] for _, n, p, _ in rows}
    owners.update({"SSA.SC.Pool.bk_tr_step": "V4648594c", "SSA.SC.Pool.back_one": "V4648594c"})
    locations = [(old, "V2a3fbcd1"), (previous, "V35c1ddb8"), (new, "V4648594c")]
    for stem, version in ((p / m, v) for p, v in locations for m in STEMS):
        defs = Path("Silmaril", stem, "Defs.lean")
        proof = Path("Silmaril/Proofs", stem.with_suffix(".lean"))
        text = "\n".join(p.read_text(encoding="utf-8") for p in (defs, proof) if p.exists())
        text = text.replace("proof_", "").replace("SSA.Pool.Env 𝔸", "Env 𝔸")
        text = text.replace("SSA.SC.Pool.", "").replace("Env.liberal M sem E", "E.liberal M sem")
        text = text.replace("Env.lazy M sem (E.liberal M sem fun _ => False) G",
                            "(E.liberal M sem fun _ => False).lazy M sem G")
        for n in ["rest", "lazy"]:
            text = text.replace(f"Env.{n} M sem E G hid", f"E.{n} M sem G hid")
        text = text.replace("SSA.V35c1ddb8.BigJoin.transfer", "BigJoin.transfer")
        # The moved BigJoin lemmas use explicit named arguments in place of dot notation.
        for n, var in (("of_image", "hy'"), ("drop_emp", "hy"), ("add_emp", "hx'")):
            text = text.replace(f"{n} (hx := {var})", f"{var}.{n}")
        for name, body in declarations(text).items():
            if version != "V4648594c" and owners.get(name) != version:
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
    rows = ["source_path\tsha256_at_35c1ddb8\tsha256_at_4648594c"]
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
    indirect = {f"lean/SSA/SC/Thread/PoolLazy{m}.lean" for m in ("BackLem", "BackHeap", "Proph")}
    if seen & set(git("diff", "--name-only", BASE, PIN).decode().splitlines()) != FILES - indirect:
        raise ValueError("Imported files changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Two-toolchain structural comparison failed")
    print(f"Verified nine paths, {len(seen)} build inputs and the Lean 4.34.0 export.")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("repo", nargs="?", type=Path, help="local Git store containing the two pins")
    args.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    options = args.parse_args()
    if options.lean_dir and not options.repo:
        args.error("--lean-dir requires a local Git store")
    if digest(DELTA.read_bytes()) != "778957d444e9a775a1f5ee2019a9d82ea906af10faeb9dc953461049d6c948eb":
        raise ValueError("Incorrect delta manifest")
    if digest(NAMES.read_bytes()) != "1b27a500047eab7af2fc3d654c46d430e4c531cd0b1eb3a1580a519c79c50bd5":
        raise ValueError("Incorrect name table")
    scripts = port_scripts()
    if digest(json.dumps(scripts, sort_keys=True).encode()) != SCRIPTS:
        raise ValueError("Unexpected declaration scripts")
    port = export(".", "port")
    if digest(port) != EXPORT or export(".", "reverse") != port:
        raise ValueError("Wrong compiler export or order-dependent declarations")
    print(f"Compared {len(scripts)} scripts and 187 signatures. Checked both import orders and 76 proof references.")
    if options.repo:
        compare(options.repo, options.lean_dir or options.repo / "lean", scripts, port)


if __name__ == "__main__":
    main()
