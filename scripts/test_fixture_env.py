"""Exercise the prebuilt group launcher without a Lean installation."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class FixtureEnvironment(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("tools/fixture-env.py", "tests/languages/python/source-scope/check_intake.py"):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, dest)
        self.tool("custom-lake", '''
            echo setup
            test "$1" = env
            test -z "$FAIL_SETUP"
            shift
            export LEAN_PATH="root with spaces=1:$LEAN_PATH"
            unset HOST_ONLY
            exec "$@"
        ''')
        self.tool("lean", '''
            test "$LEAN_PATH" = "root with spaces=1:host"
            test -z "$HOST_ONLY$SILMARIL_FIXTURE_ENV"
            echo "lean $*"
            test -z "$FAIL_LEAN"
        ''')
        (self.root / "driver.py").write_text('''
import os, runpy, subprocess
assert os.environ["HOST_ONLY"] == "yes" and os.environ["LEAN_PATH"] == "host"
intake = runpy.run_path("tests/languages/python/source-scope/check_intake.py")
subprocess.run(["lean", "generated"], env=intake["lake_environment"](), check=True)
''')

    def tool(self, name, body):
        path = self.root / name
        path.write_text("#!/bin/sh -e\n" + body)
        path.chmod(0o755)

    def check(self, **settings):
        # Keep the real check and recursive make; replace the expensive recipes.
        plan = '''
override CHECK_GROUPS := fixtures
check: private override CHECK_BUILD_TARGETS :=
check-prebuild: ; @:
fixtures:
\t$(fixture-env) lean direct
\tLAKE="$(LAKE)" python3 -I driver.py
'''
        (self.root / "Makefile").write_text((ROOT / "Makefile").read_text() + plan)
        return subprocess.run(["make", "-s", "check", "CHECK_JOBS=8",
                               "CHECK_TARGETS=Silmaril", "LAKE=custom-lake"], cwd=self.root,
                              env=dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}",
                                       HOST_ONLY="yes", LEAN_PATH="host", **settings),
                              text=True, capture_output=True)

    def test_one_setup_only_for_lean(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["setup", "lean direct", "lean generated"])

    def test_setup_and_worker_failures_stop_the_group(self):
        for failure, expected in [("FAIL_SETUP", ["setup"]), ("FAIL_LEAN", ["setup", "lean direct"])]:
            with self.subTest(failure=failure):
                result = self.check(**{failure: "yes"})
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout.splitlines(), expected)
