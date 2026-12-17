"""Check Neel Krishnaswami's eacde6ef increment using a local ssa-v2 Git store.

Run under lake env. Unsplit reference files live only in a temporary directory.
"""

import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = "e4af7af9c2c80e8a1127c424e6398732ed3f78bd"
PIN = "eacde6ef2bf24484bb990e54ee63f9546111c73c"
DOC = Path("docs/ssa/ssa-v2")
TEST = Path("tests/ssa/pe-known")
SOURCES = {"PoolSidesPE" + s: "Ref" + s for s in ("False", "Known", "Given")}
IMPORTS = {
    "PoolSidesPE": "Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms",
    "PoolUnbridge": "Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms",
    **SOURCES,
}


def table(name):
    with (DOC / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def pinned(root):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", root, *args],
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""),
        )

    if git("rev-list", "--parents", "-1", PIN).decode().split() != [PIN, BASE]:
        raise ValueError("Unexpected source parent")
    delta = git("diff", "--name-status", "--no-renames", BASE, PIN, "--", "lean/")
    changes = {"lean/SSA/SC/Thread/" + m + ".lean": "A" for m in SOURCES}
    changes.update({"lean/LAYOUT.md": "M", "lean/SSA/SC.lean": "M"})
    if sorted(delta.decode().splitlines()) != sorted(s + "\t" + p for p, s in changes.items()):
        raise ValueError("Unexpected Lean delta")
    sources = {}
    for row in table("delta-pe-known.tsv"):
        path = row["source_path"]
        added = changes.pop(path) == "A"
        for rev, key in [(BASE, "before_sha256"), (PIN, "after_sha256")]:
            digest = "-"
            if rev == PIN or not added:
                data = git("cat-file", "blob", rev + ":" + path)
                digest = hashlib.sha256(data).hexdigest()
                if added:
                    sources[Path(path).stem] = data.decode()
            if row[key] != digest:
                raise ValueError(f"Unexpected digest at {rev}:{path}")
    if changes:
        raise ValueError("Incomplete source delta")
    return sources


def inventory(sources):
    actual = []
    for mod in SOURCES:
        scope = []
        for line in re.sub(r"/-.*?-/", "", sources[mod], flags=re.S).splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end "):
                if scope.pop() != line.split()[1]:
                    raise ValueError(line)
            elif m := re.match(r"^(def|theorem) (\S+)", line):
                actual.append((mod, ".".join([*scope, m[2]]), m[1]))
        if scope:
            raise ValueError("Unclosed namespace")
    rows = table("pe-known-names.tsv")
    if actual != [(r["module"], r["source"], r["kind"]) for r in rows]:
        raise ValueError("Source declaration inventory differs")


def reference(mod, text):
    # Keep the original section variables and proof scripts. Resolve imported
    # pool types and methods where their Silmaril namespaces differ.
    text = re.sub(r"^import SSA\.SC\.Thread\.(\w+)$",
                  lambda m: "public import " + IMPORTS[m[1]], text, flags=re.M)
    text = text.replace("universe u", "@[expose] public section\nuniverse u", 1)
    text = text.replace("open SC\n", """open _root_.SSA.Pool
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
""", 1)
    text = text.replace("namespace SC.Pool", "namespace Veacde6ef.SC.Pool")
    text = text.replace("end SC.Pool", "end Veacde6ef.SC.Pool")
    for old, new in [
        ("Env 𝔸 W Fml X", "SSA.Pool.Env 𝔸 W Fml X"),
        ("SRec.mk.injEq", "_root_.SSA.SC.Pool.SRec.mk.injEq"),
        ("h.conj π", "Mv.conj h π"),
        ("h2.conj π", "Script.Mv.conj h2 π"),
        ("hg.lbl_of", "Script.Gen.lbl_of hg"),
        ("hS.env.script_conj", "Env.Named.script_conj hS.env"),
    ]:
        text = text.replace(old, new)
    # The quiet label makes nothing by reduction. Avoid generating conflicting
    # equations for an earlier edition's MvLbl.made in the counterexample.
    if mod == "PoolSidesPEFalse":
        before = "        simp [MvLbl.made]\n"
        if text.count(before) != 1:
            raise ValueError("Expected one quiet-label simplification")
        text = text.replace(before, "        exact Finset.empty_subset _\n")
    return "module\n" + text


def main(root):
    sources = pinned(root)
    inventory(sources)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
        for mod, name in SOURCES.items():
            file = Path(tmp, name + ".lean")
            file.write_text(reference(mod, sources[mod]), encoding="utf-8")
            subprocess.run([*lean, "-R", tmp, "-o", file.with_suffix(".olean"), file],
                           env=env, check=True)
        subprocess.run([*lean, "--run", TEST / "Audit.lean", "--compare"], env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: lake env python3 tests/ssa/pe-known/check_source.py SSA_V2_GIT_DIR")
    main(sys.argv[1])
