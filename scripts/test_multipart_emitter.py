"""Check root Lake setup and workspace isolation without a toolchain."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
from threading import Barrier
import unittest
from unittest.mock import Mock, patch


CHECK = Path(__file__).with_name("multipart-jsonl") / "check-emitter.py"


class MultipartEmitterTest(unittest.TestCase):
    def setUp(self):
        with patch.dict(os.environ, LAKE="custom-lake"):
            self.check = runpy.run_path(str(CHECK))
        self.env = {"LEAN_NUM_THREADS": "1"}

    @patch("subprocess.run")
    def test_only_root_emissions_share_setup(self, run):
        def capture(args, **kwargs):
            Path(args[-1]).write_text(json.dumps({"LEAN_PATH": "/a b:/c", "EXTRA": "x=y\nz"}))

        run.side_effect = capture
        emit, shared = self.check["prepare_emitter"](self.env, report=False)
        run.assert_called_once()
        self.assertEqual(run.call_args.args[0][:2], ["custom-lake", "env"])
        self.assertEqual(run.call_args.kwargs, dict(cwd=self.check["ROOT"], check=True,
                                                    env=self.env, timeout=300))
        run.reset_mock(side_effect=True)
        run.return_value = subprocess.CompletedProcess([], 0, "")
        self.assertEqual(shared, [Path("/a b"), Path("/c")])
        emit("first", "one")
        run.return_value = subprocess.CompletedProcess([], 1, "invalid input")
        emit("second", "two", reject="invalid input")
        self.assertEqual(len(run.call_args_list), 2)
        for call, source in zip(run.call_args_list, ["first", "second"]):
            self.assertEqual(call.args[0][:4], ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run"])
            self.assertEqual(call.args[0][5], source)
            self.assertEqual(call.kwargs["env"]["EXTRA"], "x=y\nz")
        run.return_value = subprocess.CompletedProcess([], 0, "ok\n")
        with tempfile.TemporaryDirectory() as scratch:
            self.check["reduce"](Path(scratch), self.env, ["Page0"], "#reduce 1", ["ok"])
        self.assertEqual(run.call_args.args[0][:3], ["custom-lake", "env", "lean"])
        self.assertEqual(run.call_args.kwargs["env"], {"LEAN_NUM_THREADS": "1"})

    @patch("subprocess.run")
    def test_full_check_reuses_root_without_changing_workspace_env(self, run):
        with tempfile.TemporaryDirectory() as scratch:
            snapshot = Path(scratch) / "snapshot"
            snapshot.write_text(json.dumps([{"LEAN_PATH": "/root/lib"}, ["HOST_ONLY"]]))
            env = dict(self.env, HOST_ONLY="yes", SILMARIL_FIXTURE_ENV=str(snapshot))
            emit, shared = self.check["prepare_emitter"](env, report=False)
            self.assertEqual(shared, [Path("/root/lib")])
            run.return_value = subprocess.CompletedProcess([], 0, "")
            emit("source", "out")
            run.assert_called_once()
            self.assertEqual(run.call_args.args[0][0], "lean")
            self.assertEqual(run.call_args.kwargs["env"], dict(self.env, LEAN_PATH="/root/lib"))
            self.assertEqual(env, dict(self.env, HOST_ONLY="yes", SILMARIL_FIXTURE_ENV=str(snapshot)))

    @patch("builtins.print")
    @patch("sys.argv", [str(CHECK)])
    def test_high_bound_failure_fails_replay(self, output):
        main = self.check["main"]
        high_bound = Mock(side_effect=SystemExit("broken high bound"))
        with patch.dict(main.__globals__, prepare_emitter=Mock(return_value=(None, [])),
                        check_edges=Mock(), check_case=Mock(), check_high_bound=high_bound):
            with self.assertRaisesRegex(SystemExit, "broken high bound"):
                main()
        high_bound.assert_called_once()
        self.assertNotIn("High-bound case passed", str(output.call_args_list))

    @patch("sys.argv", [str(CHECK)])
    def test_edges_overlap_readback_but_gate_mutations(self):
        main = self.check["main"]
        meeting = Barrier(2, timeout=10)
        caches = {}

        def edges(sandbox, env, emit, shared):
            caches["edges"] = env["LAKE_CACHE_DIR"]
            meeting.wait()
            raise SystemExit("broken edge check")

        def build(args, directory, *, env):
            if "Readback" in args:
                caches["rows"] = env["LAKE_CACHE_DIR"]
                meeting.wait()
            return 0, ""

        # Stand in for the four successful builds up to the mutation barrier.
        def files(*names):
            return dict.fromkeys(names, CHECK)

        closures = [files("Page0", "Consumer"), files("Index"), files("Index", "Page0", "Page1"),
                    files("Index", "Page0", "Page1", "Concordance")]
        mutations = Mock()
        high = Mock()
        emit = Mock(return_value=(0, ""))
        with patch.dict(main.__globals__, prepare_emitter=Mock(return_value=(emit, [])),
                        check_edges=edges, check_high_bound=high, generated=Mock(return_value={}),
                        bootstrap=Mock(), consumer=Mock(), run=build, reduce=Mock(),
                        oleans=Mock(side_effect=closures), check_index_mutations=mutations):
            with self.assertRaisesRegex(SystemExit, "broken edge check"):
                main()
        mutations.assert_not_called()
        high.assert_called_once()
        caches["high"] = high.call_args.args[1]["LAKE_CACHE_DIR"]
        self.assertEqual(len(set(caches.values())), 3)

    @patch("builtins.print")
    @patch("concurrent.futures.ThreadPoolExecutor.submit")
    def test_report_runs_all_cases_serially(self, submit, output):
        main = self.check["main"]
        order = []

        def case(directory, env, emit, shared, repeats, *, edges):
            self.assertIsNone(edges)
            order.append(repeats)

        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            with patch("sys.argv", [str(CHECK), "--report", str(report)]), patch.dict(
                main.__globals__, prepare_emitter=Mock(return_value=(None, [])),
                check_edges=lambda *args: order.append("edges"), check_case=case,
                check_high_bound=lambda *args: order.append("high"), run=Mock(return_value=(0, "lean")),
            ):
                main()
            submit.assert_not_called()
            self.assertEqual(order, ["edges", 1, 8, 32, "high"])
            self.assertEqual(len(json.loads(report.read_text())["cases"]), 3)

    @patch("subprocess.run")
    def test_report_still_measures_lake_startup(self, run):
        run.return_value = subprocess.CompletedProcess([], 0, "/root/lib\n")
        emit, shared = self.check["prepare_emitter"](self.env, report=True)
        self.assertEqual(shared, [Path("/root/lib")])
        run.return_value = subprocess.CompletedProcess([], 1, "wrong error")
        with self.assertRaisesRegex(SystemExit, "wrong error"):
            emit("source", "out", reject="expected error")
        self.assertEqual(run.call_args.args[0][:3], ["custom-lake", "env", "lean"])
        self.assertEqual(run.call_args.kwargs["env"], self.env)


if __name__ == "__main__":
    unittest.main()
