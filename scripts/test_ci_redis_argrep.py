import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = ROOT / ".github/workflows"
PROBE = "tests/servers/redis-data/probe_array_argrep.py"
PYTHON_INPUTS = (PROBE, "tests/servers/redis-data/probe_array_arscan.py", "tests/servers/redis-data/check.py")
RECORDS = ("docs/projects/redis-c1/reference.json", "docs/projects/redis-c1/experimental/array-argrep.toml")
GREP = "Silmaril/Servers/Redis/Data/Arrays/Grep"
CHECKS = f"{GREP}/Checks.lean"
PROOF = "Silmaril/Proofs/Servers/Redis/Data/Arrays/Grep/Basic.lean"
TARGET = "+Silmaril.Servers.Redis.Data.Arrays.Grep.Checks"
FULL = ["Silmaril", "+Other"]
UNKNOWN = "tools/redis-trace/unknown-input.txt"
UNKNOWN_PROBE_INPUT = "tests/servers/redis-data/unknown-input.txt"


class RedisArgrepTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name, "checkout")
        self.root.mkdir()
        shutil.copyfile(ROOT / "Makefile", self.root / "Makefile")

    def command(self, *args, env=None, check=True):
        return subprocess.run(args, cwd=self.root, env={**os.environ, **(env or {})},
                              text=True, capture_output=True, check=check)

    def write(self, path, content=""):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def commit_fixture(self):
        self.command("git", "init", "-q")
        self.command("git", "add", "-f", ".")
        self.command("git", "-c", "user.name=CI test", "-c", "user.email=ci@example.invalid",
                     "-c", "core.hooksPath=/dev/null", "commit", "--no-gpg-sign", "-qm", "Fixture")

    def scope(self, selected, *, env=None):
        result = self.command("make", "-s", "scope", "BASE=HEAD", f"CHECK_TARGETS={' '.join(FULL)}",
                              f"REDIS_ARGREP_SELECTED={str(selected).lower()}", env=env)
        return result.stdout.split()

    def test_scope_adds_the_root_and_preserves_planner_fallback(self):
        # The helper runner has no Covalence binary. Record what Make passes to
        # the planner and exercise the handling of its possible target lists.
        bin_dir = self.root.parent / "bin"
        bin_dir.mkdir()
        arguments = bin_dir / "arguments"
        planner = bin_dir / "cov-lake-cache"
        planner.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > "$PLAN_ARGS"\nprintf "%s\\n" "$PLAN_OUTPUT"\n')
        planner.chmod(0o755)
        env = {"PATH": f"{bin_dir}:{os.environ['PATH']}", "PLAN_ARGS": str(arguments), "PLAN_OUTPUT": ""}
        for helper in PYTHON_INPUTS[1:]:
            self.write(helper)
        self.commit_fixture()
        self.assertEqual(self.scope(True, env=env), [])
        self.assertTrue(set(PYTHON_INPUTS).isdisjoint(arguments.read_text().splitlines()))
        self.write(PROBE)
        self.write(CHECKS)
        self.assertEqual(self.scope(False, env=env), [])
        self.assertTrue(set(PYTHON_INPUTS).isdisjoint(arguments.read_text().splitlines()))
        for output, expected in [("", [TARGET]), (TARGET, [TARGET]), (" ".join(FULL), FULL)]:
            with self.subTest(output=output):
                self.assertEqual(self.scope(True, env={**env, "PLAN_OUTPUT": output}), expected)
                excludes = {arg for arg in arguments.read_text().splitlines()
                            if arg.startswith("tests/servers/redis-data/")}
                self.assertEqual(excludes, set(PYTHON_INPUTS))

    def test_runner_absence_execution_and_failure(self):
        workflow = (WORKFLOWS / "ci-redis-argrep.yml").read_text()
        runner = re.search(r"(?m)^        run: (.+)$", workflow)
        self.assertIsNotNone(runner)

        def run():
            return self.command("bash", "-e", "-c", runner[1], env={"PYTHON": sys.executable}, check=False)

        absent = run()
        self.assertEqual(absent.returncode, 0, absent.stderr)
        self.assertIn("suite is absent", absent.stdout)
        self.write(CHECKS)
        missing = run()
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn(PROBE, missing.stderr)
        self.write(PROBE, 'print("fixture probe ran")\n')
        passing = run()
        self.assertEqual(passing.returncode, 0, passing.stderr)
        self.assertIn("fixture probe ran", passing.stdout)
        self.write(PROBE, 'raise SystemExit("fixture probe failure")\n')
        failing = run()
        self.assertNotEqual(failing.returncode, 0)
        self.assertIn("fixture probe failure", failing.stderr)

    def test_selected_failure_blocks_aggregate_result(self):
        # Run the literal shell block in CI with synthetic GitHub needs data.
        workflow = (WORKFLOWS / "ci.yml").read_text()
        result_job = re.split(r"(?m)^  \S", workflow.split("\n  result:\n", 1)[1], maxsplit=1)[0]
        needs = re.search(r"(?m)^    needs: \[([^\n]+)\]$", result_job)[1].split(", ")
        gate = textwrap.dedent(result_job.split("\n        run: |\n", 1)[1])
        self.assertIn("redis-argrep", needs)

        for selected, probe, lean, expected in [
            (True, "success", "success", True),
            (True, "failure", "success", False),
            (True, "cancelled", "success", False),
            (True, "skipped", "success", False),
            (True, "success", "skipped", False),
            (False, "skipped", "skipped", True),
        ]:
            with self.subTest(selected=selected, probe=probe, lean=lean):
                jobs = {name: {"result": "skipped"} for name in needs}
                jobs["changes"] = {"result": "success", "outputs": {"redis-argrep": str(selected).lower()}}
                for name, outcome in [("helpers", "success"), ("redis-argrep", probe), ("lean", lean)]:
                    jobs[name]["result"] = outcome
                result = self.command("bash", "-e", "-c", gate, check=False,
                                      env={"RESULTS": json.dumps(jobs), "FORCE_ALL": "false"})
                self.assertEqual(result.returncode, 0 if expected else 1, result.stderr)

    @unittest.skipUnless(os.environ.get("ARGREP_PATHS_FILTER"), "see docs/ci.md for the pinned tools")
    def test_pinned_path_filter_and_scope(self):
        self.write("lakefile.toml", 'name = "fixture"\n[[lean_lib]]\nname = "Silmaril"\nglobs = ["Silmaril.+"]\n')
        self.write("lake-manifest.json", '{"name": "fixture", "packages": []}\n')
        self.write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
        filter_file = ".github/paths-filter.yml"
        self.write(filter_file, (ROOT / filter_file).read_text())
        for path in (*PYTHON_INPUTS, *RECORDS, UNKNOWN, UNKNOWN_PROBE_INPUT,
                     "Other.lean", f"{GREP}/Defs.lean", PROOF):
            self.write(path)
        self.write(f"{GREP}/Thms.lean", "import Silmaril.Servers.Redis.Data.Arrays.Grep.Defs\n"
                   "import Silmaril.Proofs.Servers.Redis.Data.Arrays.Grep.Basic\n")
        self.write(CHECKS, "import Silmaril.Servers.Redis.Data.Arrays.Grep.Thms\n")
        self.commit_fixture()

        declared = (*PYTHON_INPUTS, *RECORDS, CHECKS, f"{GREP}/Defs.lean", f"{GREP}/Thms.lean", PROOF)
        cases = [([path], True, [TARGET]) for path in declared]
        cases += [
            ([UNKNOWN], False, FULL),
            ([UNKNOWN_PROBE_INPUT], False, FULL),
            ([PROBE, PROOF, UNKNOWN], True, FULL),
            ([PROBE, UNKNOWN_PROBE_INPUT], True, FULL),
        ]
        for paths, selected, targets in cases:
            with self.subTest(paths=paths):
                for path in paths:
                    self.write(path, (self.root / path).read_text() + "\n")
                output = self.root.parent / "paths-output"
                output.write_text("")
                self.command("node", os.environ["ARGREP_PATHS_FILTER"], env={
                    "INPUT_BASE": "HEAD", "INPUT_FILTERS": filter_file, "GITHUB_OUTPUT": str(output),
                })
                self.assertRegex(output.read_text(), rf"(?m)^redis-argrep<<[^\n]+\n{str(selected).lower()}$")
                if not selected:
                    self.assertRegex(output.read_text(), r"(?m)^lean<<[^\n]+\ntrue$")
                self.assertEqual(self.scope(selected), targets)
                self.command("git", "restore", "--", *paths)
