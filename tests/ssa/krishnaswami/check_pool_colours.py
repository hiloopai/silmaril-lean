"""Check Neel Krishnaswami's SC pool colours from the Silmaril root."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROUNDS = "488dd80e56e92af0a1f7b2bed52e6e11b609dd8e"
PARENT = "cca8a962e129308e1466db1fc2d63aa56455f8c2"
PIN = "e274cab7fdcc7258dbd1e2fc2fb546ba56e51269"
SOURCE = "lean/SSA/SC/Thread/PoolColours.lean"
FILES = ["lean/LAYOUT.md", "lean/SSA/SC.lean", SOURCE, "notes/concurrent/README.md",
         "notes/concurrent/lean.md", "notes/concurrent/refinement.md"]
DOCS = Path("docs/ssa/ssa-v2")
TOPIC = Path("SSA/KrishnaswamiPoolColours/Thread/PoolColours")
AUDIT = Path(__file__).resolve().with_name("PoolColoursAudit.lean")
EXPORT = "63c2f80844f330f301384d852d34aad6f3f19912d247056e9c9a09b480f5db49"
SCRIPTS = "347c8739056d3021342f2c3d2b0e1b2e23b2e87938437c3755a2a3be77e932a6"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def body(text):
    # Keep section parameters, includes, omits, declaration order and tactics.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = text[text.index("variable {𝔸"):]
    return [line.rstrip() for line in text.splitlines()
            if line.strip() and line not in ("end SSA", "end SC.Pool", "end SSA.SC.Pool")]


def scripts():
    defs = body(Path("Silmaril", TOPIC, "Defs.lean").read_text(encoding="utf-8"))
    impl = Path("Silmaril/Proofs", TOPIC).with_suffix(".lean").read_text(encoding="utf-8")
    impl = impl.replace("SSA.Pool.Env 𝔸", "Env 𝔸").replace(".sansD16 ", ".sans ")
    impl = impl.replace("proof_", "")
    for lemma in ("eq_ret", "pool_val_of_ne"):
        impl = impl.replace("Step." + lemma + " hst ", "hst." + lemma + " ")
    proofs = body(impl)
    n = next(i for i, line in enumerate(defs) if line.startswith("abbrev Rd "))
    if proofs[:n] != defs[:n]:
        raise ValueError("Different section variables in the definitions and proofs")
    return defs + proofs[n:]


def check_overlay(lines):
    names = [line.split()[1] for line in lines
             if line.startswith(("theorem ", "structure ", "abbrev "))]
    if len(names) != 22 or len(set(names)) != 22:
        raise ValueError("Expected 22 distinct author declarations")
    prefixes = sorted("SSA.SC.Pool." + n for n in names
                      if not n.startswith(("RoundAt.", "Rounds.", "Colours.")))
    rows = (DOCS / "pool-colours-names.tsv").read_text(encoding="utf-8").splitlines()
    if len(prefixes) != 12 or rows != [n + "\t" + n for n in prefixes]:
        raise ValueError("Incorrect PoolColours overlay")
    earlier = (DOCS / "pool-rounds-names.tsv").read_text(encoding="utf-8").splitlines()
    for name in ("SSA.SC.Pool.RStart", "SSA.SC.Pool.RoundAt", "SSA.SC.Pool.Rounds"):
        if name + "\t" + name not in earlier:
            raise ValueError(f"Missing earlier prefix {name}")


def export(folder, mode):
    return subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", AUDIT, mode], cwd=folder,
    )


def check_source(repo, lean_dir, port, script):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env=dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1"),
        )

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    meta = git("cat-file", "commit", PIN).split(b"\n\n", 1)[0]
    if re.findall(rb"^parent (.*)$", meta, re.M) != [PARENT.encode()]:
        raise ValueError("Incorrect parent")
    diff = git("diff", "--no-renames", "--name-status", PARENT, PIN).decode().splitlines()
    if diff != [("A" if p == SOURCE else "M") + "\t" + p for p in FILES]:
        raise ValueError("Unexpected changed paths")
    rows = [f"source_path\tsha256_at_{PARENT[:8]}\tsha256_at_{PIN[:8]}"]
    for path in FILES:
        old = "-" if path == SOURCE else digest(blob(PARENT, path))
        rows.append(f"{path}\t{old}\t{digest(blob(PIN, path))}")
    if rows != (DOCS / "delta-pool-colours.tsv").read_text(encoding="utf-8").splitlines():
        raise ValueError("Wrong source inventory")
    umbrella = blob(PIN, "lean/SSA/SC.lean")
    added = b"import SSA.SC.Thread.PoolColours\n"
    if umbrella.count(added) != 1 or umbrella.replace(added, b"") != blob(PARENT, "lean/SSA/SC.lean"):
        raise ValueError("Unexpected SC umbrella change")
    if body(blob(PIN, SOURCE).decode()) != script:
        raise ValueError("Definition, statement or proof script differs from source")

    # The intervening total-mode changes are outside this import closure.
    changed = set(git("diff", "--no-renames", "--name-only", ROUNDS, PIN).decode().splitlines())
    todo = [SOURCE, "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(PIN, path)
        if (lean_dir / path.removeprefix("lean/")).read_bytes() != data:
            raise ValueError(f"Unpinned build input {path}")
        for name in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append("lean/" + name.replace(".", "/") + ".lean")
    if len(seen) != 127 + 3 or changed & seen != {SOURCE}:
        raise ValueError("PoolRounds dependencies changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Lean 4.34.0 comparison failed")
    print("Verified the six source paths, all 127 SSA inputs and identical two-toolchain exports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the three revisions")
    parser.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    args = parser.parse_args()
    if args.lean_dir and not args.repo:
        parser.error("--lean-dir requires a Git store")
    script = scripts()
    check_overlay(script)
    if digest("\n".join(script).encode()) != SCRIPTS:
        raise ValueError("Changed definitions or proof scripts")
    port = export(Path("."), "port")
    if digest(port) != EXPORT:
        raise ValueError("Signatures or values differ from the pinned author export")
    print("Verified 22 author declarations, 27 kernel signatures, Rd, projections and recursor.")
    if args.repo:
        check_source(args.repo, args.lean_dir or args.repo / "lean", port, script)


if __name__ == "__main__":
    main()
