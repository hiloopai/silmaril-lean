"""Exercise the layout script on a small source tree with the real helper checks."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LAYOUT = "scripts/check-layout.sh"
FORMATS = "scripts/languages/format_examples.py"
CONFIG = """[[lean_lib]]
name = "Silmaril"
globs = ["Silmaril", "Silmaril.Formats.+", "Silmaril.Sample.*"]
[[lean_lib]]
name = "SilmarilSpecTec"
globs = ["Silmaril.Other.+"]
[[lean_lib]]
name = "WasmIndirectGraphEntryTests"
srcDir = "wasm"
roots = ["Example"]
"""


class LayoutTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        formats = runpy.run_path(str(ROOT / FORMATS))
        for rel in (LAYOUT, FORMATS, formats["OUT"].relative_to(ROOT),
                    "scripts/check-function-imports.py", "tests/crypto/blake3-paged/reference.py",
                    *(entry[0] for entry in formats["FILES"])):
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, path)
        (self.root / "lakefile.toml").write_text(CONFIG)
        (self.root / "Silmaril.lean").touch()
        (self.root / "wasm").mkdir()
        (self.root / "wasm/Example.lean").touch()
        self.sample = self.root / "Silmaril/Sample.lean"

    def check(self, *errors):
        p = subprocess.run(["bash", LAYOUT], cwd=self.root, capture_output=True,
                           env=dict(os.environ, LC_ALL="C.UTF-8"), timeout=15)
        self.assertEqual(p.returncode, int(bool(errors)), p.stderr)
        for error in errors:
            self.assertIn(error.encode(), p.stderr)

    def test_grep_rules(self):
        self.sample.write_text("λnative_decide\n-- protected axiom X\n")
        self.check()
        self.sample.write_text("\u2003protected axiom X\n(native_decide)")
        self.check("axiom declarations", "native_decide is not allowed")
        self.sample.write_bytes(b"\xffnative_decide")
        self.check("native_decide is not allowed")

    def test_paths_and_missing_root(self):
        directory = self.root / "Silmaril/Sample"
        directory.mkdir()
        (directory / "space and\nnewline.lean").write_text("private axiom X")
        (self.root / "Silmaril.lean").unlink()
        self.check("axiom declarations", "missing or unreadable Silmaril.lean")

    def test_root_and_descendant_globs(self):
        self.sample.touch()
        (self.root / "Silmaril/Other").mkdir()
        (self.root / "Silmaril/Other/Child.lean").touch()
        self.check()
        (self.root / "Silmaril/Other.lean").touch()
        (self.root / "lakefile.toml").write_text(CONFIG.replace('"Silmaril.Other.+"',
                                                               '"Silmaril.Other.+", "Silmaril.Sample"'))
        self.check("no library globs", "['Silmaril', 'SilmarilSpecTec']")

    def test_separate_checks_still_reject(self):
        self.sample.write_text('import Silmaril.Raw.Other.Secret\n'
                               'blake3_pages_def data from_file "payload"\n')
        (self.root / "wasm/Example.lean").write_text("unsafe def x := 1")
        self.check("another topic", "proof-only Lake fixture", "is not pinned")
