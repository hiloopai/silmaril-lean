"""Run unchanged Python intake and kernel-compare the proved driver ASTs.

Build +Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Examples first.
No claim of generic text-parser correctness or native-evaluation proof.
"""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
LAKE = os.environ.get("LAKE", "lake")
HEADER = "Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Examples"


def main():
    with tempfile.TemporaryDirectory() as tmp:
        for filename, stop in (("empty.py", 0), ("one.py", 1)):
            emitted = Path(tmp) / "Emitted.lean"
            subprocess.run(["python3", "-I", str(ROOT / "tools/python-source/source_ast.py"),
                            str(HERE / filename), "--output", str(emitted)], check=True, cwd=ROOT)
            text = emitted.read_text().replace(
                "public import Silmaril.Languages.Python.Source.Syntax.Defs",
                f"public import {HEADER}", 1)
            text += ("\nexample : pythonSource = "
                     f"Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.source {stop} := rfl\n")
            emitted.write_text(text)
            subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", str(emitted)],
                           check=True, cwd=ROOT)
            print(f"PASS {filename}: actual emitted driver equals proved source {stop}")


if __name__ == "__main__":
    main()
