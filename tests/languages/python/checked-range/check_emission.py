"""Check unchanged Python intake emits exactly the kernel-proved source ASTs.

Run after building +Silmaril.Languages.Python.Symbolic.CheckedRange.Thms.
This checks these two artifacts, not a general parser-correctness theorem.
"""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
LAKE = os.environ.get("LAKE", "lake")
HEADER = "Silmaril.Languages.Python.Symbolic.CheckedRange.Thms"


def main():
    with tempfile.TemporaryDirectory() as tmp:
        for filename, stop in (("empty.py", 0), ("one.py", 1)):
            generated = Path(tmp) / "Emitted.lean"
            subprocess.run(["python3", "-I", str(ROOT / "tools/python-source/source_ast.py"),
                            str(HERE / filename), "--output", str(generated)], check=True, cwd=ROOT)
            text = generated.read_text()
            text = text.replace("public import Silmaril.Languages.Python.Source.Syntax.Defs",
                                f"public import {HEADER}", 1)
            text += ("\nexample : pythonSource = "
                     f"Silmaril.Languages.Python.Symbolic.CheckedRange.source {stop} := rfl\n")
            generated.write_text(text)
            subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", str(generated)],
                           check=True, cwd=ROOT)
            print(f"PASS {filename}: actual intake AST equals checked source {stop}")


if __name__ == "__main__":
    main()
