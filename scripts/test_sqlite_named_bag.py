"""Check the named-bag build and replay dependencies without a Lean installation."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "examples/sqlite-named-bag/check.sh"
LINKED = "Silmaril.Elf.Corpus.SqliteLinkedFatalCall"
LIBRARY = [
    "Silmaril.Semantics.FunctionBag.Spec.Typed.Defs",
    f"{LINKED}.Evidence", f"{LINKED}.Defs",
    "Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.Execution", f"{LINKED}.Thms",
]
FIXTURES = ["DiagnosticPredicateResults", "SqliteSourceSpec.Checks", "SqliteNamedBag"]


class NamedBagTest(unittest.TestCase):
    def check_script(self, *, width="8", snapshot="prebuilt", limit="", fail=""):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lake = root / "lake"
            lake.write_text('''#!/bin/bash
set -eu
if [[ $1 == build ]]; then
  [[ $2 == --wfail && $# == 11 ]]
  touch "$WORK/built"
  exit 0
fi
[[ $1 == env && -f $WORK/built ]]
shift
exec "$@"
''')
            lean = root / "lean"
            lean.write_text('''#!/bin/bash
set -eu
[[ $1 == -DautoImplicit=false && $2 == -DwarningAsError=true ]]
scratch=${LEAN_PATH%%:*}
if [[ $3 == tools/compiler-explorer/Replay.lean ]]; then
  task="replay $SILMARIL_REPLAY_MODULE"
  if [[ $SILMARIL_REPLAY_MODULE != Silmaril.* ]]; then
    [[ -f $scratch/SqliteNamedBag.olean ]]
  fi
else
  [[ $4 == -o && $5 == "$scratch/"*.olean ]]
  task="compile ${5##*/}"
  if [[ $task == 'compile SqliteNamedBag.olean' ]]; then
    [[ -f $scratch/DiagnosticPredicateResults.olean && -f $scratch/SqliteSourceSpec/Checks.olean ]]
    if [[ $FAIL == gate ]]; then echo 'bad depends on axioms: [unexpected]'; fi
  fi
  touch "$5"
fi
echo "$task"
echo "$task" >&2
echo "$task" >> "$WORK/launches"
if [[ $task == "$FAIL" ]]; then exit 17; fi
''')
            for tool in (lake, lean):
                tool.chmod(0o755)
            scratch = root / "scratch"
            scratch.mkdir()
            env = dict(os.environ, LAKE=str(lake), PATH=f"{root}:{os.environ['PATH']}",
                       TMPDIR=str(scratch), WORK=tmp, FAIL=fail, CHECK_JOBS=width,
                       SILMARIL_FIXTURE_ENV=snapshot, LEAN_REPLAY_JOBS=limit)
            result = subprocess.run(["bash", SCRIPT], env=env, text=True, capture_output=True, timeout=10)
            self.assertEqual(list(scratch.iterdir()), [])
            return result, (root / "launches").read_text().splitlines()

    def test_wide_and_fallback_preserve_all_verdicts_in_order(self):
        expected = ["compile DiagnosticPredicateResults.olean", "compile Checks.olean",
                    "compile SqliteNamedBag.olean"] + [f"replay {m}" for m in LIBRARY + FIXTURES]
        for options in ({}, {"width": "7"}, {"snapshot": ""}, {"limit": "1"}):
            with self.subTest(options=options):
                result, launches = self.check_script(**options)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), expected)
                self.assertEqual(result.stderr.splitlines(), expected)
                self.assertCountEqual(launches, expected)
                if options:
                    self.assertEqual(launches[:3], expected[:3])

    def test_wide_failures_drain_library_and_block_fixture_replays(self):
        for fail in ("compile DiagnosticPredicateResults.olean", "compile Checks.olean",
                     "compile SqliteNamedBag.olean", "gate", f"replay {LIBRARY[2]}"):
            with self.subTest(fail=fail):
                result, launches = self.check_script(fail=fail)
                self.assertEqual(result.returncode, 1 if fail == "gate" else 17, result.stderr)
                self.assertIn("unexpected" if fail == "gate" else fail, result.stdout)
                self.assertCountEqual([s for s in launches if s.startswith("replay ")],
                                      [f"replay {m}" for m in LIBRARY])
                if fail in ("compile DiagnosticPredicateResults.olean", "compile Checks.olean"):
                    self.assertNotIn("compile SqliteNamedBag.olean", launches)
