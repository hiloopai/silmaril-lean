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

    def test_prebuilt_staged_imports_follow_workspace(self):
        del os.environ["LEAN_PATH"]
        run_lean(self.lake, "A.lean", LEAN_PATH="private directory")
        self.assertNotIn("LEAN_PATH", os.environ)
        del os.environ["SILMARIL_FIXTURE_ENV"]
        run_lean(self.lake, "B.lean", LEAN_PATH="private directory")
        flags = "-DautoImplicit=false -DwarningAsError=true"
        self.assertEqual(self.log.read_text().splitlines(), [
            f"shared:host:private directory||{flags} A.lean",
            f"lake:private directory||{flags} B.lean",
        ])


class TemporalSource(unittest.TestCase):
    def drive(self, *, jobs="8", fail=None):
        root = ROOT / "tests/semantics"
        main = runpy.run_path(str(root / "tla-temporal-source/check.py"))["main"]
        calls = []
        paths = {}
        ready = Barrier(3, timeout=10)
        cache_readers = Barrier(2, timeout=10)
        out = io.TextIOWrapper(io.BytesIO())

        def check(lake, *args, stdout, **env):
            name = Path(args[-1]).stem
            calls.append(name)
            if name in ("LiveHourClock", "CachePredicates"):
                key = "LIVE_CLOCK" if name == "LiveHourClock" else "VMEM"
                paths[name] = Path(env[f"SILMARIL_TLA_{key}_FIXTURES"])
                self.assertTrue((paths[name] / "Naturals.tla").is_file())
            if jobs == "8" and name in ("Flexible", "LiveHourClock", "CachePredicates"):
                ready.wait()
            if name in ("WriteThroughCacheEnqueue", "WriteThroughCacheRefinement"):
                cache = paths["CachePredicates"]
                self.assertEqual(env["SILMARIL_TLA_MEMORY_FIXTURES"], str(cache))
                self.assertTrue((cache / "InstanceReplay.olean").is_file())
                self.assertNotIn("-o", args)
                if jobs == "8":
                    cache_readers.wait()
            if name == fail:
                raise subprocess.CalledProcessError(42, name)
            if "-o" in args:
                Path(args[args.index("-o") + 1]).touch()
            (stdout or out.buffer).write(f"{name}\n".encode())

        modules = {
            str(root / "tla-parser/check.py"): dict(
                staging, run_lean=check, download=lambda url, path, digest: path.touch(),
            ),
        }
        for suite in ("tla-source-acceptance", "tla-named-functions"):
            path = str(root / suite / "check.py")
            modules[path] = runpy.run_path(path)
        with (
            patch.dict(os.environ, SILMARIL_FIXTURE_ENV="snapshot", CHECK_JOBS=jobs),
            patch("sys.argv", ["check.py"]), patch("sys.stdout", out),
            patch("runpy.run_path", side_effect=modules.__getitem__), patch("subprocess.run") as build,
        ):
            if fail:
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    main()
                self.assertEqual(failure.exception.returncode, 42)
            else:
                main()
            build.assert_called_once()
            self.assertIn("--wfail", build.call_args.args[0])
            self.assertTrue(build.call_args.kwargs["check"])
        self.assertEqual(len(set(paths.values())), 2 if jobs == "8" else 1)
        self.assertFalse(any(path.exists() for path in paths.values()))
        return calls, out.buffer.getvalue()

    def test_wide_preserves_narrow_verdicts(self):
        narrow, expected = self.drive(jobs="7")
        wide, actual = self.drive()
        self.assertEqual(len(wide), 12)
        self.assertCountEqual(wide, narrow)
        self.assertEqual(actual, expected)

    def test_cache_reader_failures_preserve_serial_cutoff_and_wide_join(self):
        enqueue, refinement = "WriteThroughCacheEnqueue", "WriteThroughCacheRefinement"
        for bad in (enqueue, refinement):
            with self.subTest(bad=bad):
                narrow, expected = self.drive(jobs="7", fail=bad)
                wide, actual = self.drive(fail=bad)
                self.assertEqual(refinement in narrow, bad == refinement)
                self.assertIn(enqueue, wide)
                self.assertIn(refinement, wide)
                self.assertEqual(actual, expected)

    def test_each_lane_fails_closed_and_drains_siblings(self):
        for bad, successor in [("Flexible", "ActionComposition"), ("LiveHourClock", "FairnessReplay"),
                               ("InstanceReplay", "WriteThroughCacheRefinement")]:
            with self.subTest(bad=bad):
                calls, _ = self.drive(fail=bad)
                self.assertNotIn(successor, calls)
                for last in ("ActionComposition", "FairnessReplay", "WriteThroughCacheRefinement"):
                    if last != successor:
                        self.assertIn(last, calls)
