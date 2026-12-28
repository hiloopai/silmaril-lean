"""Check root Lake setup and workspace isolation without a toolchain."""
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


CHECK = Path(__file__).with_name("multipart-jsonl") / "check-emitter.py"


class MultipartEmitterTest(unittest.TestCase):
    def setUp(self):
        with patch.dict(os.environ, LAKE="custom-lake"):
            self.check = runpy.run_path(str(CHECK))
        self.env = {"LEAN_NUM_THREADS": "1"}

    @patch("subprocess.run")
    @patch("subprocess.check_output", return_value=b"LEAN_PATH=/a b:/c\0EXTRA=x=y\nz\0")
    def test_only_root_emissions_share_setup(self, setup, run):
        run.return_value = subprocess.CompletedProcess([], 0, "")
        emit, shared = self.check["prepare_emitter"](self.env, report=False)
        self.assertEqual(shared, [Path("/a b"), Path("/c")])
        emit("first", "one")
        run.return_value = subprocess.CompletedProcess([], 1, "invalid input")
        emit("second", "two", reject="invalid input")
        setup.assert_called_once_with(["custom-lake", "env", "env", "-0"], cwd=self.check["ROOT"],
                                      env=self.env, timeout=300)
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
