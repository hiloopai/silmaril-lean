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
        for rel in (LAYOUT, "scripts/check-layout.py", FORMATS, formats["OUT"].relative_to(ROOT),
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

    def test_private_imports_use_region_and_topic(self):
        path = self.root / "Silmaril/Sample/Topic/Defs.lean"
        path.parent.mkdir(parents=True)
        path.write_text("public meta import all Silmaril.Proofs.Sample.Topic.Detail\n"
                        "import Silmaril.Raw.Sample.Topic.Other\n-- import Silmaril.Raw.Other.Topic")
        self.check()
        path.write_bytes(b"import Silmaril.Raw.Other.Topic.Detail\r\n"
                         b"public meta import all Silmaril.Proofs.Sample.TopicExtra.Detail")
        self.check("imports Silmaril.Raw.Other.Topic.Detail from another topic",
                   "imports Silmaril.Proofs.Sample.TopicExtra.Detail from another topic")

    def test_pins_are_recomputed_and_respect_guard_msgs(self):
        payload = self.sample.with_name("payload")
        payload.touch()
        self.sample.write_text('#guard_msgs in\nblake3_pages_def bad from_file "missing"\n'
                               'blake3_pages_def data from_file "payload"\n'
                               '  blake3 "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"')
        self.check()
        payload.write_bytes(b"modified")
        self.check("not the pinned")
        payload.unlink()
        self.check("payload is missing")

    def test_undecodable_source_without_candidates_still_fails(self):
        self.sample.write_bytes(b"-- \xff")
        self.check("decode")

    def test_worker_read_error_fails_the_scan(self):
        self.sample.symlink_to("missing")
        self.check("FileNotFoundError", "Sample.lean")

    def test_collects_errors_across_batches_without_following_directory_links(self):
        outside = self.root / "outside"
        outside.mkdir()
        (outside / "Bad.lean").write_text("axiom forbidden : False")
        (self.root / "Silmaril/Link").symlink_to(outside, target_is_directory=True)
        self.check()

        errors = []
        for i in range(4):
            directory = self.root / f"Silmaril/Sample/Topic{i}"
            directory.mkdir(parents=True)
            for j in range(130):
                (directory / f"File{j}.lean").touch()
            (directory / "Bad.lean").write_text(f"import Silmaril.Raw.Other.Topic{i}.Detail")
            errors.append(f"imports Silmaril.Raw.Other.Topic{i}.Detail from another topic")
        self.check(*errors)

    def test_separate_checks_still_reject(self):
        self.sample.write_text('import Silmaril.Raw.Other.Secret\n'
                               'blake3_pages_def data from_file "payload"\n')
        (self.root / "wasm/Example.lean").write_text("unsafe def x := 1")
        self.check("another topic", "proof-only Lake fixture", "is not pinned")
