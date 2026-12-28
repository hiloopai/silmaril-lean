"""Exercise SQLite's replay launchers without a toolchain in the CI helpers job."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
DRIVER = TOOLS / "compiler-explorer/Replay.lean"


class SqliteReplayTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        lake = root / "custom-lake"
        lake.write_text('''#!/bin/bash
set -eu
if [[ $1 == build && $2 == --wfail ]]; then exit 0; fi
[[ $1 == env ]]
shift
echo setup
exec "$@"
''')
        lean = root / "lean"
        lean.write_text('''#!/bin/bash
set -eu
if [[ ${!#} == */DiagnosticPredicateResults.lean ]]; then
  while read -r cmd kind name; do
    if [[ $cmd == '#print' && $kind == axioms ]]; then
      echo "'$name' does not depend on any axioms"
    fi
  done < "${!#}"
else
  [[ $LEAN_PATH == *:inherited ]]
  echo "worker $SILMARIL_REPLAY_MODULE $*"
  if [[ $SILMARIL_REPLAY_MODULE == "${FAIL-}" ]]; then exit 17; fi
fi
''')
        lake.chmod(0o755)
        lean.chmod(0o755)
        self.env = dict(os.environ, LAKE=str(lake), LEAN_PATH="inherited",
                        PATH=f"{root}:{os.environ['PATH']}", SILMARIL_REPLAY_MODULE="stale")

    def run_tool(self, tool, *args, fail=""):
        return subprocess.run([sys.executable, "-IB", TOOLS / tool / "replay.py", *args],
                              env=dict(self.env, FAIL=fail), text=True, capture_output=True)

    def test_diagnostic_compiles_then_shares_one_replay_environment(self):
        result = self.run_tool("sqlite-diagnostic-predicates", "--lean-only")
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines.count("setup"), 2)
        workers = [line for line in lines if line.startswith("worker ")]
        self.assertEqual(len(workers), 14)
        for line in workers:
            self.assertTrue(line.endswith(f" -DautoImplicit=false -DwarningAsError=true {DRIVER}"), line)
        self.assertEqual(workers[-1].split()[1], "DiagnosticPredicateResults")

    def test_canonical_stops_on_failure_in_one_environment(self):
        first = "Silmaril.Proofs.X86.PureLeaf.Canonical.Sound"
        second = "Silmaril.X86.PureLeaf.Canonical.Thms"
        result = self.run_tool("sqlite-canonical-pure", fail=second)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), [
            "setup",
            f"worker {first} -DwarningAsError=true {DRIVER}",
            f"worker {second} -DwarningAsError=true {DRIVER}",
        ])

    def test_empty_batch_fails(self):
        result = subprocess.run(["bash", DRIVER.with_name("replay-modules.sh"), "-DautoImplicit=false"],
                                env=self.env, text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing replay modules", result.stderr)


if __name__ == "__main__":
    unittest.main()
