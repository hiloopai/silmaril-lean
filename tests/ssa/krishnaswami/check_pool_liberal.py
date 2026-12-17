"""Check Neel Krishnaswami's finite round advances and liberal environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

COLOURS = "e274cab7fdcc7258dbd1e2fc2fb546ba56e51269"
PARENT = "152e0b8d7b75e24dc87f992e0e7a1d6d2f182ed9"
PIN = "c93ed2c83d55637022dc372f55ffaeef75a74928"
SCRIPTS = {
    "PoolColoursAdv": "178d72db147e5addfefee8071ec81ca55b8341400037fb8d73da5a2af2f6218e",
    "PoolLiberal": "9952c24ee236623f14612daedea74e307cd6bc85e2720db89be258055f0d1e82",
}
SOURCES = {name: f"lean/SSA/SC/Thread/{name}.lean" for name in SCRIPTS}
DOCS = Path("docs/ssa/ssa-v2")
TOPIC = Path("SSA/KrishnaswamiPoolLiberal/Thread")
AUDIT = Path(__file__).resolve().with_name("PoolLiberalAudit.lean")
DELTA = DOCS / "delta-pool-liberal.tsv"
INVENTORY = "2f21ab6a4b657e5e0678ae2ed258cedc196527c31d9fcce314063f233996e701"
EXPORT = "2dab5c7046f33287263081f23d566e6fb7ba1ff1a8d172290b1994c351a18501"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def body(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = text[text.index("universe u"):]
    return [line.rstrip() for line in text.splitlines() if line.strip()]


def scripts(topic):
    """Reassemble Neel's declarations with their original section variables."""
    def restore(path):
        text = path.read_text(encoding="utf-8")
        text = text.replace("open _root_.SSA.Pool", "open SC")
        text = text.replace("SSA.Pool.Env 𝔸", "Env 𝔸").replace(".sansD16 ", ".sans ")
        text = text.replace("Env.liberal M sem E F", "E.liberal M sem F")
        return body(text.replace("proof_", ""))
    defs = restore(Path("Silmaril", TOPIC, topic, "Defs.lean"))
    impl = restore(Path("Silmaril/Proofs", TOPIC, topic + ".lean"))
    if topic == "PoolColoursAdv":
        split = impl.index("section Adv")
        if impl[:split] != defs[:split]:
            raise ValueError("Different section variables")
        return defs[:-2] + impl[split:]
    # FMap.without precedes this namespace. The proofs of the support
    # and token lemmas originally preceded LbThr and Env.liberal.
    split = impl.index("namespace SC.Pool")
    v = defs.index("namespace SC.Pool")
    i = next(i for i, line in enumerate(impl) if line.startswith("theorem LibSt.supports"))
    if impl[:i] != defs[:split] + defs[v:v + 4] + [defs[defs.index("end LibSt") + 1]]:
        raise ValueError("Different section variables")
    marker = "variable {M : Machine 𝔸 S W}"
    j, k = defs.index(marker), impl.index(marker)
    return defs[:j] + impl[i:k] + defs[j:-2] + impl[k + 1:]


def check_overlay(port):
    # Retain the narrowest family prefixes. In particular Env and Start
    # themselves still fall back to SSA.Pool.
    prefixes = set()
    for row in port.splitlines():
        record = json.loads(row)
        if len(record) != 6:
            continue  # auxiliary proof types and the finite-set implementations
        name = record[0]
        if not name.startswith("SSA.") or name.startswith("SSA.SC.Pool.Colours."):
            continue
        for family in ("SSA.SC.Pool.LibSt", "SSA.SC.Pool.LbThr"):
            if name.startswith(family + "."):
                name = family
        prefixes.add(name)
    expected = [f"{n}\t{n}" for n in sorted(prefixes)]
    rows = (DOCS / "pool-liberal-names.tsv").read_text(encoding="utf-8").splitlines()
    if len(prefixes) != 18 or expected != rows:
        raise ValueError("Incorrect liberal environment overlay")
    earlier = (DOCS / "pool-colours-names.tsv").read_text(encoding="utf-8").splitlines()
    if "SSA.SC.Pool.Colours\tSSA.SC.Pool.Colours" not in earlier:
        raise ValueError("Missing Colours prefix")


def export(folder, mode):
    return subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", AUDIT, mode], cwd=folder,
    )


def check_source(repo, lean_dir, port):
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
    changes = git("diff", "--no-renames", "--name-status", PARENT, PIN).decode().splitlines()
    rows = [f"source_path\tsha256_at_{PARENT[:8]}\tsha256_at_{PIN[:8]}"]
    for change in changes:
        status, path = change.split("\t")
        if status != ("A" if path in SOURCES.values() else "M"):
            raise ValueError(f"Unexpected change {path}")
        old = "-" if status == "A" else digest(blob(PARENT, path))
        rows.append(f"{path}\t{old}\t{digest(blob(PIN, path))}")
    if rows != DELTA.read_text(encoding="utf-8").splitlines():
        raise ValueError("Wrong source inventory")
    umbrella = blob(PIN, "lean/SSA/SC.lean")
    for name, path in SOURCES.items():
        added = f"import SSA.SC.Thread.{name}\n".encode()
        if umbrella.count(added) != 1 or body(blob(PIN, path).decode()) != scripts(name):
            raise ValueError(f"Import or scripts differ for {name}")
        umbrella = umbrella.replace(added, b"")
    if umbrella != blob(PARENT, "lean/SSA/SC.lean"):
        raise ValueError("Unexpected SC umbrella change")

    changed = set(git("diff", "--no-renames", "--name-only", COLOURS, PIN).decode().splitlines())
    todo = [*SOURCES.values(), "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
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
    if len(seen) != 130 + 3 or changed & seen != set(SOURCES.values()):
        raise ValueError("PoolColours dependencies changed")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=lean_dir)
    if b"version 4.34.0," not in version or export(lean_dir, "source") != port:
        raise ValueError("Lean 4.34.0 comparison failed")
    print("Verified seven changed paths, 133 build inputs and identical two-toolchain exports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the three revisions")
    parser.add_argument("--lean-dir", type=Path, help="prebuilt author project, default REPO/lean")
    args = parser.parse_args()
    if args.lean_dir and not args.repo:
        parser.error("--lean-dir requires a Git store")
    if digest(DELTA.read_bytes()) != INVENTORY:
        raise ValueError("Incorrect source delta")
    for name, expected in SCRIPTS.items():
        if digest("\n".join(scripts(name)).encode()) != expected:
            raise ValueError(f"Changed definitions or proof scripts in {name}")
    port = export(Path("."), "port")
    if digest(port) != EXPORT:
        raise ValueError("Signatures or values differ from the pinned author export")
    check_overlay(port)
    print("Verified 32 author declarations, 46 kernel signatures, values and 19 proof forwarders.")
    if args.repo:
        check_source(args.repo, args.lean_dir or args.repo / "lean", port)


if __name__ == "__main__":
    main()
