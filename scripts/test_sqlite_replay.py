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
if [[ ${!#} == */SqliteSourceSpec/*.lean ]]; then
  [[ $1 == -DwarningAsError=true && $2 == -DautoImplicit=false && $4 == -o ]]
  name=${5##*/}
  echo "compile ${name%.olean}"
  if [[ ${name%.olean} == "${FAIL-}" ]]; then
    echo "rejected ${name%.olean}" >&2
    exit 17
  fi
  touch "$5"
elif [[ ${!#} == */DiagnosticPredicateResults.lean ]]; then
  [[ $1 == -DautoImplicit=false && $2 == -DwarningAsError=true && $5 == -o ]]
  if [[ $FAIL == compile ]]; then echo 'rejected compile'; exit 17; fi
  touch "$6"
  if [[ $FAIL == report ]]; then exit 0; fi
  while read -r cmd kind name; do
    if [[ $cmd == '#print' && $kind == axioms ]]; then
      echo "'$name' does not depend on any axioms"
    fi
  done < "${!#}"
else
  [[ $LEAN_PATH == *:inherited ]]
  if [[ $SILMARIL_REPLAY_MODULE == DiagnosticPredicateResults ]]; then
    [[ -f ${LEAN_PATH%%:*}/DiagnosticPredicateResults.olean ]]
  fi
  if [[ $SILMARIL_REPLAY_MODULE == SqliteSourceSpec.* ]]; then
    dir=${LEAN_PATH%%:*}/SqliteSourceSpec
    [[ -f $dir/Checks.olean && -f $dir/Negative.olean ]]
  fi
  echo "$SILMARIL_REPLAY_MODULE" >> "$LAUNCH_LOG"
  echo "worker $SILMARIL_REPLAY_MODULE $*"
  if [[ $SILMARIL_REPLAY_MODULE == "${FAIL-}" ]]; then
    echo "rejected $SILMARIL_REPLAY_MODULE" >&2
    exit 17
  fi
fi
''')
        lake.chmod(0o755)
        lean.chmod(0o755)
        self.log = root / "launches"
        self.env = dict(os.environ, LAUNCH_LOG=str(self.log), LAKE=str(lake), LEAN_PATH="inherited",
                        PATH=f"{root}:{os.environ['PATH']}", SILMARIL_REPLAY_MODULE="stale")

    def run_tool(self, tool, *args, fail=""):
        return subprocess.run([sys.executable, "-IB", TOOLS / tool / "replay.py", *args],
                              env=dict(self.env, FAIL=fail), text=True, capture_output=True)

    def test_diagnostic_compiles_then_shares_one_replay_environment(self):
        self.env.pop("SILMARIL_FIXTURE_ENV", None)
        result = self.run_tool("sqlite-diagnostic-predicates", "--lean-only")
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines.count("setup"), 2)
        workers = [line for line in lines if line.startswith("worker ")]
        self.assertEqual(len(workers), 14)
        for line in workers:
            self.assertTrue(line.endswith(f" -DautoImplicit=false -DwarningAsError=true {DRIVER}"), line)
        self.assertEqual(workers[-1].split()[1], "DiagnosticPredicateResults")

    def test_diagnostic_wide_preserves_order_and_respects_limits(self):
        self.env.update(SILMARIL_FIXTURE_ENV="prebuilt", CHECK_JOBS="8", LEAN_REPLAY_JOBS="1")
        serial = self.run_tool("sqlite-diagnostic-predicates", "--lean-only")
        self.assertEqual(serial.returncode, 0, serial.stderr)
        expected = [s for s in serial.stdout.splitlines() if s != "setup"]
        for width, limit, setups in (("8", "", 3), ("7", "", 2), ("8", "2", 2)):
            with self.subTest(width=width, limit=limit):
                self.env.update(CHECK_JOBS=width, LEAN_REPLAY_JOBS=limit)
                result = self.run_tool("sqlite-diagnostic-predicates", "--lean-only")
                self.assertEqual(result.returncode, 0, result.stderr)
                lines = result.stdout.splitlines()
                self.assertEqual(lines.count("setup"), setups)
                self.assertEqual([s for s in lines if s != "setup"], expected)

    def test_diagnostic_wide_drains_on_build_report_or_replay_failure(self):
        self.env.update(SILMARIL_FIXTURE_ENV="prebuilt", CHECK_JOBS="8", LEAN_REPLAY_JOBS="")
        machine = "Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Defs"
        for fail in ("compile", "report", machine):
            with self.subTest(fail=fail):
                self.log.unlink(missing_ok=True)
                result = self.run_tool("sqlite-diagnostic-predicates", "--lean-only", fail=fail)
                self.assertNotEqual(result.returncode, 0)
                if fail == "report":
                    self.assertIn("missing or disallowed axiom report", result.stderr)
                else:
                    self.assertIn(f"rejected {fail}", result.stdout + result.stderr)
                launched = self.log.read_text().splitlines()
                self.assertEqual(len(launched), 7)
                self.assertTrue(all("PureLeaf.Listing" in m or "SqliteDiagnosticPredicates" in m
                                    for m in launched))

    def test_canonical_stops_on_failure_in_one_environment(self):
        first = "Silmaril.Proofs.X86.PureLeaf.Canonical.Sound"
        second = "Silmaril.X86.PureLeaf.Canonical.Thms"
        self.env["CHECK_JOBS"] = "8"
        result = self.run_tool("sqlite-canonical-pure", fail=second)
        self.assertEqual(self.log.read_text().splitlines(), [first, second])
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), [
            "setup",
            f"worker {first} -DwarningAsError=true {DRIVER}",
            f"worker {second} -DwarningAsError=true {DRIVER}",
        ])

    def source_spec(self, width="8", jobs="", fail=""):
        script = TOOLS.parent / "examples/sqlite-source-spec/check.sh"
        env = dict(self.env, CHECK_JOBS=width, LEAN_REPLAY_JOBS=jobs,
                   SILMARIL_FIXTURE_ENV="prebuilt", FAIL=fail)
        return subprocess.run(["bash", script, "--lean"], env=env, text=True,
                              capture_output=True, timeout=10)

    def test_source_spec_wide_and_limited_schedules_preserve_order(self):
        serial = self.source_spec(jobs="1")
        self.assertEqual(serial.returncode, 0, serial.stderr)
        lines = serial.stdout.splitlines()
        self.assertEqual(lines[:4], ["setup", "compile Checks", "setup", "compile Negative"])
        self.assertEqual(sum(line.startswith("worker ") for line in lines), 11)
        for width, jobs, setups in (("8", "", 4), ("7", "", 3), ("8", "2", 3)):
            with self.subTest(width=width, jobs=jobs):
                result = self.source_spec(width, jobs)
                self.assertEqual(result.returncode, 0, result.stderr)
                output = result.stdout.splitlines()
                self.assertEqual(output.count("setup"), setups)
                self.assertEqual([s for s in output if s != "setup"], [s for s in lines if s != "setup"])

    def test_source_spec_drains_failed_first_wave_without_starting_second(self):
        for fail in ("Checks", "Negative", "Silmaril.Compiler.C.PureSpec.Defs"):
            with self.subTest(fail=fail):
                self.log.unlink(missing_ok=True)
                result = self.source_spec(fail=fail)
                self.assertEqual(result.returncode, 17, result.stderr)
                self.assertIn(f"rejected {fail}", result.stderr)
                launched = self.log.read_text().splitlines()
                self.assertEqual(len(launched), 6)
                self.assertTrue(all("PureSpec" in name for name in launched))

    def replay(self, jobs, *modules, fail="", width="4"):
        env = dict(self.env, LEAN_PATH="scratch:inherited", FAIL=fail, CHECK_JOBS=width)
        if jobs is None:
            env.pop("LEAN_REPLAY_JOBS", None)
        else:
            env["LEAN_REPLAY_JOBS"] = jobs
        return subprocess.run(["bash", DRIVER.with_name("replay-modules.sh"), "--parallel", *modules],
                              env=env, text=True, capture_output=True, timeout=10)

    def test_wide_batch_preserves_order_flags_and_duplicates(self):
        modules = ("-DautoImplicit=false", "One", "Two", "Three", "Four", "Five", "Six",
                   "Seven", "Eight", "One", "Nine")
        serial = self.replay("1", *modules, width="8")
        wide = self.replay(None, *modules, width="8")
        self.assertEqual(serial.returncode, 0, serial.stderr)
        self.assertEqual(wide.returncode, 0, wide.stderr)
        self.assertEqual(wide.stdout, serial.stdout)
        self.assertEqual(wide.stdout.splitlines(), [
            f"worker {name} -DautoImplicit=false -DwarningAsError=true {DRIVER}" for name in modules[1:]
        ])

    def test_first_failure_drains_only_the_bounded_wave(self):
        modules = tuple(f"Module{i}" for i in range(9))
        for width, jobs, limit in (("7", None, 4), ("8", None, 8), ("16", "99", 8),
                                   ("8", "6", 6), ("7", "6", 4), ("8", "1", 1), ("bad", None, 4)):
            with self.subTest(width=width, jobs=jobs):
                self.log.unlink(missing_ok=True)
                result = self.replay(jobs, *modules, fail=modules[0], width=width)
                self.assertEqual(result.returncode, 17, result.stderr)
                self.assertEqual(result.stderr, "rejected Module0\n")
                self.assertCountEqual(self.log.read_text().splitlines(), modules[:limit])

    def test_parallel_matches_serial_including_duplicates_and_partial_batch(self):
        modules = ("One", "Two", "Three", "One", "Four")
        serial = self.replay("1", *modules)
        self.assertEqual(serial.returncode, 0, serial.stderr)
        self.assertEqual(serial.stdout.splitlines(),
                         [f"worker {m} -DwarningAsError=true {DRIVER}" for m in modules])
        parallel = self.replay("2", *modules)
        self.assertEqual(parallel.returncode, 0, parallel.stderr)
        self.assertEqual(parallel.stdout, serial.stdout)

    def test_parallel_failure_stops_before_next_batch(self):
        modules = ("One", "Two", "Three", "Four", "Five")
        for fail in modules:
            with self.subTest(fail=fail):
                self.log.unlink(missing_ok=True)
                result = self.replay("99", *modules, fail=fail)
                self.assertEqual(result.returncode, 17, result.stderr)
                self.assertIn(f"worker {fail} ", result.stdout)
                self.assertEqual(result.stderr, f"rejected {fail}\n")
                launched = modules if fail == "Five" else modules[:4]
                self.assertCountEqual(self.log.read_text().splitlines(), launched)

    def test_parallel_invalid_limit_fails_before_launch(self):
        for jobs in ("0", "-2", "1+1"):
            result = self.replay(jobs, "One")
            self.assertEqual(result.returncode, 2)
            self.assertIn("positive integer", result.stderr)
        self.assertFalse(self.log.exists())

    def test_empty_batch_fails(self):
        result = subprocess.run(["bash", DRIVER.with_name("replay-modules.sh"), "-DautoImplicit=false"],
                                env=self.env, text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing replay modules", result.stderr)


if __name__ == "__main__":
    unittest.main()
