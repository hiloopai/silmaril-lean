"""Check Neel Krishnaswami's 2d0080c6 increment using a local ssa-v2 Git store.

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

BASE = "c44d1a9d3a0624998e63e1219a4112ad1ee31bd5"
PIN = "2d0080c609ab86c94ceec0991a2a93b69b488fdf"
DOC = Path("docs/ssa/ssa-v2")
TEST = Path("tests/ssa/pe-proved")
SOURCES = {
    "PoolSidesPE" + s: "Ref" + s
    for s in ("Inv", "Fit", "StepA", "StepB", "Step", "Move", "Probe", "Run")
}
IMPORTS = {
    "PoolSidesPEGiven": "Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms",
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
    # The imported obligations and the preceding proofs are unchanged.
    pe = "eacde6ef2bf24484bb990e54ee63f9546111c73c"
    for suffix in ("", "False", "Known", "Given"):
        path = "lean/SSA/SC/Thread/PoolSidesPE" + suffix + ".lean"
        before, after = git("rev-parse", pe + ":" + path, PIN + ":" + path).splitlines()
        if before != after:
            raise ValueError(f"Changed dependency {path}")
    delta = git("diff", "--name-status", "--no-renames", BASE, PIN, "--", "lean/")
    changes = {"lean/SSA/SC/Thread/" + m + ".lean": "A" for m in SOURCES}
    changes.update({"lean/LAYOUT.md": "M", "lean/SSA/SC.lean": "M"})
    if sorted(delta.decode().splitlines()) != sorted(s + "\t" + p for p, s in changes.items()):
        raise ValueError("Unexpected Lean delta")
    sources = {}
    for row in table("delta-pe-proved.tsv"):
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
            if line.startswith(("namespace ", "section ")):
                scope.append(line.split())
            elif line.startswith("end "):
                if scope.pop()[1] != line.split()[1]:
                    raise ValueError(line)
            elif m := re.match(r"^(?:@\[simp\] )?(def|structure|instance|theorem) (\S+)", line):
                names = [k for kind, k in scope if kind == "namespace"]
                actual.append((mod, ".".join([*names, m[2]]), m[1]))
        if scope:
            raise ValueError("Unclosed namespace")
    rows = table("pe-proved-names.tsv")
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
open _root_.SSA.Veacde6ef.SC.Pool
""", 1)
    text = text.replace("namespace SC.Pool", "namespace V2d0080c6.SC.Pool")
    text = text.replace("end SC.Pool", "end V2d0080c6.SC.Pool")
    text = text.replace(" Lbl 𝔸 W Fml", " SSA.Pool.Lbl 𝔸 W Fml")
    text = text.replace(":= cell_of_join hj", ":= PEProbe.cell_of_join hj")
    text = text.replace("(FinPerm.swap u u' • s).PoolSide PL PT",
                        "Slot.PoolSide PL PT (FinPerm.swap u u' • s)")
    text = re.sub(r"s\.PoolSide (PL₁? PT₁?)", r"Slot.PoolSide \1 s", text)
    text = re.sub(r"(hK₂?)\.supp_env", r"(Known.supp_env \1)", text)
    # Make these two reductions directly to avoid regenerating matcher equations.
    substitutions = {
        "PoolSidesPEMove": ("cases l <;> simp [Lbl.new, Lbl.made]",
                            "cases l <;> first | exact Finset.Subset.refl _ | exact Finset.empty_subset _"),
        "PoolSidesPEProbe": ("hI.env .env Cfg.env_mem_slots (by simp [Slot.PoolSide])",
                             "hI.env .env Cfg.env_mem_slots (fun h => h)"),
    }
    if mod in substitutions:
        before, after = substitutions[mod]
        if text.count(before) != 1:
            raise ValueError(f"Expected one proof substitution in {mod}")
        text = text.replace(before, after)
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
        sys.exit("Usage: lake env python3 tests/ssa/pe-proved/check_source.py SSA_V2_GIT_DIR")
    main(sys.argv[1])
