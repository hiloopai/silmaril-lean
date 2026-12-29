"""Check the TLA+ Lean launcher without downloading fixtures or building Lean."""
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
from threading import Barrier
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
run_lean = staging["run_lean"]
run_independent = staging["run_independent"]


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

    def test_narrow_or_standalone_stops_before_next_fixture(self):
        for jobs in ("7", "8"):
            os.environ["CHECK_JOBS"] = jobs
            if jobs == "8":
                del os.environ["SILMARIL_FIXTURE_ENV"]
            with self.assertRaises(subprocess.CalledProcessError):
                run_independent(self.lake, [(["bad.lean"], {}), (["later.lean"], {})])
            self.assertEqual(len(self.log.read_text().splitlines()), 1)
            self.log.unlink()

    def test_wide_overlaps_but_reports_in_order_through_first_failure(self):
        os.environ["CHECK_JOBS"] = "8"
        started = Barrier(3, timeout=10)
        finished = []

        def check(lake, name, *, stdout, stderr, fixture):
            self.assertEqual(lake, self.lake)
            started.wait()
            stdout.write(f"{fixture}\n".encode())
            stderr.write(f"{name}\n".encode())
            finished.append(name)
            if name != "A":
                raise subprocess.CalledProcessError(ord(name), name)

        out = io.TextIOWrapper(io.BytesIO())
        err = io.TextIOWrapper(io.BytesIO())
        checks = [([name], {"fixture": name.lower()}) for name in "ABC"]
        with (
            patch.dict(run_independent.__globals__, run_lean=check),
            patch("sys.stdout", out),
            patch("sys.stderr", err),
            self.assertRaises(subprocess.CalledProcessError) as failure,
        ):
            run_independent(self.lake, checks)
        self.assertCountEqual(finished, "ABC")
        self.assertEqual(failure.exception.returncode, ord("B"))
        self.assertEqual(out.buffer.getvalue(), b"a\nb\n")
        self.assertEqual(err.buffer.getvalue(), b"A\nB\n")
