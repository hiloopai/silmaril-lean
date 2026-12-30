"""Exercise the serial logic graph probe without building the library."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
PROBE = "scripts/logic-graph/test-incremental.sh"


class IncrementalGraph(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in (PROBE, "tools/fixture-env.py"):
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, target)
        self.scratch = self.root / "scratch dir"
        self.scratch.mkdir()
        self.records = self.root / "silmaril/logic-graph/pending.toml"
        self.records.parent.mkdir(parents=True)
        self.records.write_bytes(b"# original\n")
        self.tool("custom-lake", '''
            test "$LEAN_PATH" = host
            test -z "$SILMARIL_FIXTURE_ENV"
            if [ "$1" = env ]; then
                echo setup >> calls
                test "$FAIL" != setup
                shift
                export LEAN_PATH="workspace with spaces:host"
                exec "$@"
            fi
            test "$*" = "build --wfail SilmarilLogicGraphData"
            echo build >> calls
            n=$(grep -c '^build$' calls)
            test "$FAIL" != "build$n"
            cp silmaril/logic-graph/pending.toml loaded
        ''')
        self.tool("lean", '''
            test "$LEAN_PATH" = "workspace with spaces:host"
            test -z "$SILMARIL_FIXTURE_ENV"
            grep -Fxq '#silmaril logic_pending' "$1"
            echo list >> calls
            n=$(grep -c '^list$' calls)
            case "$WRONG:$n" in
                1:1|3:3) echo pending.incremental-probe ;;
                2:2) echo 'no records' ;;
                duplicate:2) cat loaded loaded ;;
                *) cat loaded ;;
            esac
            test "$FAIL" != "list$n"
        ''')

    def tool(self, name, body):
        path = self.root / name
        path.write_text("#!/bin/sh -e\n" + body)
        path.chmod(0o755)

    def probe(self, fail="", wrong=""):
        (self.root / "calls").write_text("")
        env = dict(os.environ, LAKE="custom-lake", PATH=f"{self.root}:{os.environ['PATH']}",
                   LEAN_PATH="host", TMPDIR=str(self.scratch), FAIL=fail, WRONG=wrong)
        env.pop("SILMARIL_FIXTURE_ENV", None)
        result = subprocess.run([PROBE], cwd=self.root, env=env, capture_output=True, text=True)
        self.assertEqual(self.records.read_bytes(), b"# original\n")
        self.assertEqual(list(self.scratch.iterdir()), [])
        return result

    def test_one_setup_three_strict_builds_and_fresh_listings(self):
        result = self.probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "test-incremental: ok\n")
        self.assertEqual((self.root / "calls").read_text().splitlines(),
                         ["build", "setup", "list", "build", "list", "build", "list"])

    def test_fails_closed_and_restores(self):
        for failure in ("setup", "build1", "list1", "build2", "list2", "build3", "list3"):
            with self.subTest(failure=failure):
                self.assertNotEqual(self.probe(fail=failure).returncode, 0)
        for phase, reason in [("1", "already loaded"), ("2", "did not rebuild"),
                              ("duplicate", "did not rebuild"), ("3", "left the removed")]:
            with self.subTest(phase=phase):
                result = self.probe(wrong=phase)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stderr)
