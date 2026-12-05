"""Regression tests for Batch E's independent kernel subprocesses."""

from contextlib import redirect_stdout
import importlib.util
import io
import os
from pathlib import Path
import subprocess
from threading import Event
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("batch_e_replay", Path(__file__).with_name("replay.py"))
batch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(batch)


class ReplayModulesTests(unittest.TestCase):
    def test_out_of_order_completions_preserve_report_order(self):
        second_done = Event()

        def run(command, **kwargs):
            if command == [batch.LAKE, "env", "env", "-0"]:
                return b"PATH=/toolchain\0LEAN_PATH=/build\0CONFIG=x=y\0"
            self.assertEqual(command[0], "lean")
            env = kwargs["env"]
            self.assertEqual(env["PATH"], "/toolchain")
            self.assertEqual(env["LEAN_PATH"], os.pathsep.join(("/audit", "/build")))
            self.assertEqual(env["CONFIG"], "x=y")
            self.assertEqual(env["LEAN_NUM_THREADS"], "1")
            module = env["SILMARIL_REPLAY_MODULE"]
            if module == "First":
                self.assertTrue(second_done.wait(10), "the second replay never started")
            else:
                second_done.set()
            return f"leanchecker {module}: ok\n"

        out = io.StringIO()
        with patch.object(subprocess, "check_output", side_effect=run) as launch, redirect_stdout(out):
            batch.replay_modules(["lean"], Path("/audit"), ("First", "Second"))
        self.assertEqual(launch.call_count, 3)
        self.assertEqual(out.getvalue(), "leanchecker First: ok\nleanchecker Second: ok\n")

    def test_worker_failure_propagates_its_diagnostic(self):
        def run(command, **kwargs):
            if command == [batch.LAKE, "env", "env", "-0"]:
                return b"LEAN_PATH=/build\0"
            if kwargs["env"]["SILMARIL_REPLAY_MODULE"] == "Broken":
                raise subprocess.CalledProcessError(1, command, output="kernel rejected Broken\n")
            return "leanchecker First: ok\n"

        with patch.object(subprocess, "check_output", side_effect=run), redirect_stdout(io.StringIO()):
            with self.assertRaises(subprocess.CalledProcessError) as failure:
                batch.replay_modules(["lean"], Path("/audit"), ("First", "Broken"))
        self.assertEqual(failure.exception.output, "kernel rejected Broken\n")


if __name__ == "__main__":
    unittest.main()
