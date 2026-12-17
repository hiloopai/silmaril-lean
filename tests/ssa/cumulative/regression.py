"""Run with lake env python3 regression.py /absolute/path/to/comparator."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

FIXTURE = """namespace SSA
inductive Box where
  | mk (field : Nat)
theorem identity {x : Nat} : x = x := rfl
private def bound : Nat := 3
theorem bounded : 2 < bound := by decide
theorem matched (x : Option Nat) :
    0 < (match x with | some 0 => 3 | _ => 10) := by split <;> decide
-- Generated definitions without source ranges. Only the second occurs
-- in the public type, and neither name is private or a matcher.
open Lean in
run_cmd Elab.Command.liftCoreM do
  for (n, v) in [(`SSA.seed, mkNatLit 5), (`SSA.limit, mkConst `SSA.seed)] do
    addDecl (.defnDecl { name := n, levelParams := [], type := mkConst `Nat,
                         value := v, hints := .abbrev, safety := .safe })
theorem positive : 0 < limit := by decide
end SSA
"""

CASES = [
    ("SSA.Box.mk", "field : Nat", "field : Bool", "different"),
    ("SSA.identity", "{x : Nat}", "(x : Nat)", "binders"),
    ("SSA.bounded", "bound : Nat := 3", "bound : Nat := 10", "different"),
    ("SSA.matched", "some 0", "some 1", "different"),
    ("SSA.seed", "mkNatLit 5", "mkNatLit 6", "value"),
]


def test(checker, folder):
    env = os.environ.copy()
    env["LEAN_PATH"] = str(folder) + os.pathsep + env.get("LEAN_PATH", "")
    target = "Silmaril.SSA.Fixture"

    def compile_fixture(module, source):
        path = folder / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(source, encoding="utf-8")
        subprocess.run(
            ["lean", "-DwarningAsError=true", "-R", folder, "-o", path.with_suffix(".olean"), path],
            check=True, env=env,
        )

    compile_fixture("SSA", "import Lean\n" + FIXTURE)
    data = folder / "source.jsonl"
    with data.open("w") as f:
        subprocess.run([checker, "export-fixture"], check=True, env=env, stdout=f)
    names = folder / "names.tsv"
    # Even a translation carrying the private helper to its namesake must
    # detect a change in the proposition. The matcher already shares a name.
    names.write_text("_private.SSA.0.SSA.bound\tSSA.bound\n")

    def compare(source, *layers):
        compile_fixture(target, "module\npublic meta import Lean\n@[expose] public section\n" + source.replace("private def", "def"))
        return subprocess.run(
            [checker, "verify-fixture", data, names, *layers, target],
            env=env, capture_output=True, text=True,
        )

    plain = compare(FIXTURE)
    if plain.returncode:
        raise RuntimeError(f"Unchanged fixture failed: {plain.stderr}\n{plain.stdout}")
    extras = {r[2] for r in (s.split("\t") for s in plain.stdout.splitlines()) if r[1] == "0"}
    if extras != {"SSA.seed", "SSA.limit"}:
        raise RuntimeError(f"Expected two unpositioned dependencies, got {extras}")
    for name, before, after, expected in CASES:
        changed = compare(FIXTURE.replace(before, after))
        rows = [line.split("\t") for line in changed.stdout.splitlines()]
        failures = {r[2]: r[5] for r in rows if r[5] not in ("same", "defeq")}
        failures.update({r[2]: "value" for r in rows if r[6] == "different"})
        if (not changed.returncode or len(rows) != 8 or failures != {name: expected}
                or "1 mismatches among 8" not in changed.stderr):
            raise RuntimeError(f"Unexpected result for {name}: {changed.stderr}\n{changed.stdout}")
        print(f"Correctly rejected {name} ({expected})")

    # A newer family prefix supersedes an older exact spelling. Within
    # that layer the longest prefix wins. Unrelated base entries survive.
    names.write_text("SSA.Box.mk\tSSA.absent\nSSA.identity\tSSA.renamed\n")
    layer = folder / "next.tsv"
    layer.write_text("SSA.Box\tSSA.Crate\n")
    revised = FIXTURE.replace("inductive Box", "inductive Crate").replace("theorem identity", "theorem renamed")
    broad = compare(revised, layer)
    if broad.returncode:
        raise RuntimeError(f"New prefix did not override the old exact key: {broad.stderr}")
    with layer.open("a") as f:
        f.write("SSA.Box.mk\tSSA.Crate.make\n")
    revised = revised.replace("| mk", "| make")
    layered = compare(revised, layer)
    if layered.returncode:
        raise RuntimeError(f"Layered comparison failed: {layered.stderr}")
    with layer.open("a") as f:
        f.write("SSA.Box\tSSA.Crate\n")
    duplicate = compare(revised, layer)
    if not duplicate.returncode or "Duplicate source name SSA.Box" not in duplicate.stderr:
        raise RuntimeError("Failed to reject a duplicate name in the new layer")
    print("Checked map precedence and rejected a duplicate key")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("comparator", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        test(args.comparator.resolve(strict=True), Path(tmp))
