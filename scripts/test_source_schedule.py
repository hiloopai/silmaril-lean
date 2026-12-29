"""Exercise the full source group's layout barrier and failure propagation."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class SourceSchedule(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "scripts").mkdir()
        for name, arg in (("scripts/check-layout.sh", "layout"), ("python3", "$2"), ("node", "$1")):
            stub = self.root / name
            stub.write_text(f'#!/bin/sh\necho "{arg}"\ntest "{arg}" != "$FAIL"\n')
            stub.chmod(0o755)

    def check(self, jobs, fail=""):
        # Keep going so that a missed dependency cannot hide behind Make's
        # default stop-on-error behavior.
        result = subprocess.run(
            ["make", "-ks", f"-j{jobs}", "-f", ROOT / "Makefile", "check-source",
             "CHECK_JOBS=8", "CHECK_GROUP_BUILD=:", "PYTHON=python3"],
            cwd=self.root, env=dict(os.environ, FAIL=fail, PATH=f"{self.root}:{os.environ['PATH']}"),
            text=True, capture_output=True, timeout=15,
        )
        self.assertEqual(result.returncode, 2 if fail else 0, result.stderr)
        return result.stdout.splitlines()

    def test_layout_blocks_every_suite(self):
        self.assertEqual(self.check(8, "layout"), ["layout"])

    def test_parallel_checks_match_serial_and_propagate_errors(self):
        serial = self.check(1)
        parallel = self.check(8)
        self.assertEqual(parallel[0], "layout")
        self.assertCountEqual(parallel, serial)
        for validator, regression in (
            ("tools/acl2-x86isa/check_frontier_dependencies.py", "tests/acl2/check_frontier_dependencies.py"),
            ("tools/acl2-x86isa/check_closure_dependencies.py", "tests/acl2/check_closure_dependencies.py"),
            ("scripts/check-wasm-checkers.py", "examples/wasm-checkers/test-lrat.mjs"),
            ("tools/acl2-x86isa/check_object_order.py", "tests/acl2/check_object_order.py"),
        ):
            with self.subTest(validator=validator):
                self.assertLess(parallel.index(validator), parallel.index(regression))
                failed = self.check(8, validator)
                self.assertIn(validator, failed)
                self.assertNotIn(regression, failed)
