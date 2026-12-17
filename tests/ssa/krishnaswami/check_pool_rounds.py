"""Verify Neel Krishnaswami's SC round readings. Run from the Silmaril root."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

PINS = (
    "f103e7f4d8610c940e6caaf04c34d377ca9d05e1",
    "c9b457c7427e104b406c859571feed3e904c24d8",
    "febd0daa75b9e777f692472af7a5555358c766b9",
    "488dd80e56e92af0a1f7b2bed52e6e11b609dd8e",
)
FILE = "lean/SSA/SC/Thread/PoolRounds.lean"
DOC = Path("docs/ssa/ssa-v2")
TOPIC = Path("SSA/KrishnaswamiPoolRounds/Thread/PoolRounds")
AUDIT = Path(__file__).resolve().with_name("PoolRoundsAudit.lean")
EXPORT = "a211f8de53f2236870c1fbc5c80919d638df26932503be564821cb9b70129208"
SCRIPTS = "a7ededfdfa6c10e8ce9ae469c38af337c9e4b4dc280cf7f39e402563de26eb9d"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(text):
    # The 13 declarations have indented bodies. The Lean comparison checks
    # section parameters and their implicitness in the elaborated signatures.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    blocks = re.findall(r"^(?:structure|theorem) .*?(?=^\S|\Z)", text, re.M | re.S)
    result = {}
    for block in blocks:
        name = block.split()[1]
        if name in result:
            raise ValueError(f"Duplicate declaration {name}")
        result[name] = block.rstrip()
    return result


def scripts():
    header = Path("Silmaril", TOPIC)
    impl = Path("Silmaril/Proofs", TOPIC).with_suffix(".lean")
    # Restore author spellings, retaining whitespace inside the tactic proofs.
    def read(path):
        text = path.read_text(encoding="utf-8").replace("SSA.Pool.Env", "Env")
        text = text.replace("proof_", "")
        return declarations(re.sub(r"\b(sans|split_fits|split_side)D16\b", r"\1", text))

    records = read(header / "Defs.lean")
    theorems = read(header / "Thms.lean")
    proofs = read(impl)
    if (len(records), len(theorems), len(proofs)) != (3, 10, 9):
        raise ValueError("Incorrect number of split declarations")
    if proofs.keys() != theorems.keys() - {"RoundAt.known"}:
        raise ValueError("Incorrect proof split")
    return {**records, **theorems, **proofs}


def fingerprint(blocks):
    return digest(json.dumps(blocks, ensure_ascii=False, sort_keys=True).encode())


def export(folder, mode):
    return subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", AUDIT, mode], cwd=folder,
    )


def verify_source(repo, lean_dir, port, blocks):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env=dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1"),
        )

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    pin = PINS[-1]
    files = ["lean/LAYOUT.md", "lean/SSA/SC.lean", FILE, "notes/concurrent/README.md",
             "notes/concurrent/lean.md", "notes/concurrent/refinement.md"]
    changes = [[files[4]], [files[5]], files]
    for old, new, paths in zip(PINS, PINS[1:], changes):
        meta = git("cat-file", "commit", new).split(b"\n\n", 1)[0]
        if re.findall(rb"^parent (.*)$", meta, re.M) != [old.encode()]:
            raise ValueError(f"Incorrect parent at {new}")
        diff = git("diff", "--no-renames", "--name-status", old, new).decode().splitlines()
        if diff != [("A" if p == FILE else "M") + "\t" + p for p in paths]:
            raise ValueError(f"Incorrect delta at {new}")
    rows = ["source_path\t" + "\t".join("sha256_at_" + p[:8] for p in PINS)]
    for path in files:
        ids = ["-" if path == FILE and rev != pin else digest(blob(rev, path)) for rev in PINS]
        rows.append("\t".join([path] + ids))
    if (DOC / "delta-pool-rounds.tsv").read_text(encoding="utf-8").splitlines() != rows:
        raise ValueError("Wrong source manifest")
    umbrella = blob(pin, files[1])
    added = b"import SSA.SC.Thread.PoolRounds\n"
    if umbrella.count(added) != 1 or umbrella.replace(added, b"") != blob(PINS[0], files[1]):
        raise ValueError("Unexpected change to SC imports")
    if declarations(blob(pin, FILE).decode()) != blocks:
        raise ValueError("Source declarations or proof scripts differ")

    # Check the staged build inputs even when the Git store and build are separate.
    todo = [FILE, "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(pin, path)
        if (lean_dir / path.removeprefix("lean/")).read_bytes() != data:
            raise ValueError(f"Unpinned build input {path}")
        for name in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append("lean/" + name.replace(".", "/") + ".lean")
    if len(seen) != 126 + 3:
        raise ValueError("Incorrect source closure")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version:
        raise ValueError("Expected the author's Lean 4.34.0")
    if export(lean_dir, "source") != port:
        raise ValueError("Two-toolchain type or value mismatch")
    print("Verified three deltas, 126 SSA modules and identical two-toolchain exports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with all four revisions")
    parser.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    args = parser.parse_args()
    if args.lean_dir and not args.repo:
        parser.error("--lean-dir requires a Git store")
    names = ["SSA.SC.Pool." + n for n in ("RStart", "RoundAt", "Rounds", "list_choose")]
    overlay = (DOC / "pool-rounds-names.tsv").read_text(encoding="utf-8").splitlines()
    if overlay != [n + "\t" + n for n in names]:
        raise ValueError("Incorrect cumulative name overlay")
    blocks = scripts()
    if fingerprint(blocks) != SCRIPTS:
        raise ValueError("Changed declaration or proof script")
    port = export(Path("."), "port")
    if digest(port) != EXPORT:
        raise ValueError("Public signatures or values differ from the pinned author export")
    print("Verified 13 author declarations, 37 kernel signatures, 18 projections and three recursors.")
    if args.repo:
        verify_source(args.repo, args.lean_dir or args.repo / "lean", port, blocks)


if __name__ == "__main__":
    main()
