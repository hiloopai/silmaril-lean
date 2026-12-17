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
end SSA
"""

CASES = [
    ("SSA.Box.mk", "field : Nat", "field : Bool", "different"),
    ("SSA.identity", "{x : Nat}", "(x : Nat)", "binders"),
    ("SSA.bounded", "bound : Nat := 3", "bound : Nat := 10", "different"),
    ("SSA.matched", "some 0", "some 1", "different"),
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

    compile_fixture("SSA", FIXTURE)
    data = folder / "source.jsonl"
    with data.open("w") as f:
        subprocess.run([checker, "export"], check=True, env=env, stdout=f)
    names = folder / "names.tsv"
    # Even a translation carrying the private helper to its namesake must
    # detect a change in the proposition. The matcher already shares a name.
    names.write_text("_private.SSA.0.SSA.bound\tSSA.bound\n")

    def compare(source):
        compile_fixture(target, "module\n@[expose] public section\n" + source.replace("private def", "def"))
        return subprocess.run(
            [checker, "verify-fixture", data, names, target],
            env=env, capture_output=True, text=True,
        )

    plain = compare(FIXTURE)
    if plain.returncode:
        raise RuntimeError(f"Unchanged fixture failed: {plain.stderr}\n{plain.stdout}")
    for name, before, after, expected in CASES:
        changed = compare(FIXTURE.replace(before, after))
        rows = [line.split("\t") for line in changed.stdout.splitlines()]
        failures = {r[2]: r[5] for r in rows if r[5] not in ("same", "defeq")}
        if (not changed.returncode or len(rows) != 5 or failures != {name: expected}
                or "1 mismatches among 5" not in changed.stderr):
            raise RuntimeError(f"Unexpected result for {name}: {changed.stderr}\n{changed.stdout}")
        print(f"Correctly rejected {name} ({expected})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("comparator", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        test(args.comparator.resolve(strict=True), Path(tmp))
