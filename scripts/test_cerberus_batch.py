"""Check the prebuilt Cerberus recipe without requiring Lake or Lean."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
BATCH = "tools/cerberus-batch.py"


class CerberusBatchTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "tools").mkdir()
        for name in ("Makefile", BATCH, "tools/fixture-env.py"):
            shutil.copy2(ROOT / name, self.root / name)
        (self.root / "lake.json").write_text('[{"LEAN_PATH":"from Lake"},[]]')

    def tool(self, name, body):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh -e\n" + body)
        path.chmod(0o755)

    def check(self, targets, *, jobs=8, build=":", dry=False):
        return subprocess.run(
            ["make", "-n" if dry else "-s", "check-runtime-cerberus", f"CHECK_JOBS={jobs}",
             f"CHECK_GROUP_BUILD={build}", "CHECK_TARGETS=" + targets], cwd=self.root,
            env=dict(os.environ, LC_ALL="C", PATH=f"{self.root}:{os.environ['PATH']}", LEAN_PATH="host",
                     SILMARIL_FIXTURE_ENV=str(self.root / "lake.json")),
            capture_output=True, text=True, timeout=15,
        )

    def test_only_prebuilt_multi_fixture_recipes_use_runner(self):
        for plan in (self.check("CerberusTests", build="lake build --wfail", dry=True),
                     self.check("+tests.cerberus.ShiftRuntime", dry=True)):
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertIn("--run", plan.stdout)
            self.assertNotIn(BATCH, plan.stdout)
        plan = self.check("CerberusTests", dry=True)
        self.assertEqual(plan.returncode, 0, plan.stderr)
        self.assertEqual(plan.stdout.count(BATCH), 4)

    def test_only_wide_checks_overlap(self):
        self.tool("lean", '''
            case "$3" in
                */NullPointerEquality.lean)
                    if [ "$CHECK_JOBS" = 8 ]; then
                        for i in $(seq 1 500); do
                            if test -f sibling; then break; fi
                            sleep 0.01
                        done
                        test -f sibling
                    fi
                    exit 19;;
                */BitwiseRuntime.lean) touch sibling;;
            esac
        ''')
        scope = "+tests.cerberus.NullPointerEquality +tests.cerberus.BitwiseRuntime"
        for jobs in (7, 8):
            result = self.check(scope, jobs=jobs)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 19", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)

    def test_empty_batch_and_signal_are_failures(self):
        self.tool("killed", 'kill -TERM "$$"')
        for args, status in [([], 1), (["--"], 1), (["--", "./killed"], 143)]:
            result = subprocess.run([sys.executable, "-IS", BATCH, *args], cwd=self.root,
                                    capture_output=True)
            self.assertEqual(result.returncode, status)

    def test_selected_lean_failure_stops_before_next_wave(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            test "$1 $2" = "-DwarningAsError=true --run"
            echo "$3"
            case "$3" in
                */ShiftRuntime.lean) echo rejected >&2; exit 17;;
                */CjsonPredicateContext.lean) touch unexpected;;
            esac
        ''')
        result = self.check("CerberusTests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("rejected", result.stderr)
        names = ("NullPointerEquality", "BitwiseRuntime", "MemberRuntime", "ShiftRuntime")
        self.assertEqual(result.stdout.splitlines(), [f"tests/cerberus/{n}.lean" for n in names])
        self.assertFalse((self.root / "unexpected").exists())

    def test_native_failure_stops_before_host_comparisons(self):
        for name in ("context", "machine"):
            self.tool(f".lake/build/bin/ci_cjson_array_item_{name}", f'''
                test "$LEAN_PATH" = host
                echo {name}
                if [ {name} = machine ]; then exit 23; fi
            ''')
        result = self.check("ci_cjson_array_item_machine ci_cjson_array_item_context")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), ["context", "machine"])
        self.assertIn("Error 23", result.stderr)
        self.assertNotIn("check_cjson", result.stderr)
