"""Regression checks for the Wasm release inventory and report inputs."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest


TOOLS = Path(__file__).resolve().parents[1] / "tools/binaryen-lean"


class ReleaseTests(unittest.TestCase):
    def test_nested_comments_and_runtime_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools = root / "tools/binaryen-lean"
            tools.mkdir(parents=True)
            check = tools / "check-release-manifest.py"
            shutil.copyfile(TOOLS / check.name, check)
            (root / "lakefile.toml").write_text(
                '[[lean_exe]]\nname = "demo"\nroot = "Main"\nsrcDir = "tools/binaryen-lean"\n')
            (tools / "release-manifest.json").write_text(json.dumps({
                "frontend": {"binary": "demo", "entrypoint": "tools/binaryen-lean/Main.lean",
                             "runtime_root": "Runtime"},
                "forbidden_runtime_fragments": ["Proofs"], "tools": [],
                "additional_standalones": [], "standalone_isolation": {}, "missing_tools": [],
            }))
            (tools / "Main.lean").write_text("import Runtime\n")
            (tools / "Proofs.lean").write_text("module\n")
            runtime = tools / "Runtime.lean"
            comments = "-- /- ignored\n/- nested /- --/\nimport Proofs\n-/"
            runtime.write_text(comments + "-- import Proofs")
            with contextlib.redirect_stdout(io.StringIO()):
                code = runpy.run_path(str(check))["code"]
            self.assertEqual(code(comments + "-- import Proofs"), "\n\n\n")
            self.assertEqual(code("a/-x-/b/-unclosed\nα"), "ab\n")
            runtime.write_text(comments + "public import Proofs\n")
            with self.assertRaisesRegex(AssertionError, "Proofs"):
                runpy.run_path(str(check))

    def test_file_digest(self):
        digest = runpy.run_path(str(TOOLS / "check-release.py"))["sha256"]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "wasm-opt"
            with self.assertRaises(FileNotFoundError):
                digest(path)
            for data in (b"", bytes(range(256)) * 4096 + b"tail"):
                path.write_bytes(data)
                self.assertEqual(digest(path), hashlib.sha256(data).hexdigest())
