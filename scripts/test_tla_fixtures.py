"""Check the TLA+ Lean launcher without downloading fixtures or building Lean."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
run_lean = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))["run_lean"]


class TlaFixtures(unittest.TestCase):
    def setUp(self):
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.log = work / "calls"
        self.lake = work / "custom-lake"
        self.lake.write_text('''#!/bin/sh -e
            test "$1" = env
            shift
            export LEAN_PATH="lake:$LEAN_PATH"
            exec "$@"
        ''')
        self.lake.chmod(0o755)
        lean = work / "lean"
        lean.write_text('''#!/bin/sh -e
            echo "$LEAN_PATH|$SILMARIL_TLA_VMEM_FIXTURES|$*" >> "$LOG"
            test "$3" != bad.lean
        ''')
        lean.chmod(0o755)
        snapshot = work / "lake.json"
        snapshot.write_text(json.dumps([{"LEAN_PATH": "shared:host"}, []]))
        self.enterContext(patch.dict(
            os.environ, clear=True, PATH=f"{work}:{os.environ['PATH']}",
            LEAN_PATH="host", LOG=str(self.log), SILMARIL_FIXTURE_ENV=str(snapshot),
        ))

    def test_only_root_fixtures_reuse_setup(self):
        run_lean(self.lake, "--run", "A.lean", "arg", SILMARIL_TLA_VMEM_FIXTURES="my fixtures")
        run_lean(self.lake, "B.lean", LEAN_PATH="staged:host")
        del os.environ["SILMARIL_FIXTURE_ENV"]
        run_lean(self.lake, "C.lean")
        flags = "-DautoImplicit=false -DwarningAsError=true"
        self.assertEqual(self.log.read_text().splitlines(), [
            f"shared:host|my fixtures|{flags} --run A.lean arg",
            f"lake:staged:host||{flags} B.lean",
            f"lake:host||{flags} C.lean",
        ])

    def test_failure_stops_replay(self):
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            run_lean(self.lake, "bad.lean")
            run_lean(self.lake, "unreachable.lean")
        self.assertEqual(failure.exception.returncode, 1)
        self.assertEqual(len(self.log.read_text().splitlines()), 1)
