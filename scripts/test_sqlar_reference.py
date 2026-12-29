"""Exercise SQLAR's prebuilt schedule and failures without compiling fixtures."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


DRIVER = Path(__file__).resolve().parents[1] / "tests/formats/sqlar/reference.sh"
STUB = '''#!/usr/bin/env bash
set -eu
case ${0##*/} in
  sha256sum) cat >/dev/null; exit 0 ;;
  cc) touch "${!#}"; exit 0 ;;
  python3)
    [[ $1 == -I && $2 == tests/formats/sqlar/check.py && -f $3 ]]
    stage=python ;;
  custom-lake)
    case "$*" in
      '--wfail build +Silmaril.Formats.Sqlite.Sqlar.Logical.Eval') stage=build ;;
      'env lean -DwarningAsError=true --run tests/formats/sqlar/Catalog.lean '*) stage=catalog ;;
      'env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlar/Selectors.lean '*) stage=selectors ;;
      *) exit 90 ;;
    esac ;;
esac
echo "$stage" >> calls
if [[ $SYNC && ( $stage == python || $stage == catalog ) ]]; then
  test -f built
  touch "$stage"
  for ((i=0; i<500; i++)); do
    if [[ -f python && -f catalog ]]; then break; fi
    sleep 0.01
  done
  [[ -f python && -f catalog ]]
fi
echo "$stage"
if [[ $stage == "$FAIL" ]]; then exit 42; fi
if [[ $stage == build ]]; then touch built; fi
'''


class SqlarReference(unittest.TestCase):
    def driver(self, *, prebuilt=True, standalone=False, fail=""):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "corpus/sqlite/upstream/sqlite-amalgamation-3540100").mkdir(parents=True)
        scratch = root / "scratch"
        scratch.mkdir()
        for name in ("custom-lake", "cc", "python3", "sha256sum"):
            path = root / name
            path.write_text(STUB)
            path.chmod(0o755)
        env = dict(PATH=f"{root}:{os.environ['PATH']}", LAKE="custom-lake", TMPDIR=str(scratch),
                   SQLAR_C=str(DRIVER), FAIL=fail, SYNC="yes" if prebuilt and not standalone else "")
        if prebuilt:
            env["SILMARIL_FIXTURE_ENV"] = "snapshot"
        args = ["--standalone"] if standalone else []
        run = subprocess.run(["bash", DRIVER, *args], cwd=root, env=env, timeout=20,
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 42 if fail else 0, run.stderr)
        self.assertEqual(list(scratch.iterdir()), [])
        return run.stdout.splitlines(), (root / "calls").read_text().splitlines()

    def test_overlap_preserves_verdict_order(self):
        output, calls = self.driver()
        self.assertEqual(output, ["python", "catalog", "build", "selectors"])
        self.assertCountEqual(calls, output)
        for options in ({"prebuilt": False}, {"standalone": True}):
            self.assertEqual(self.driver(**options), (output, output))

    def test_build_failure_stops_before_fixtures(self):
        self.assertEqual(self.driver(fail="build"), (["build"], ["build"]))

    def test_probe_failures_propagate(self):
        output, calls = self.driver(fail="catalog")
        self.assertNotIn("selectors", calls)
        self.assertEqual(output, ["python", "catalog"])
        output, _ = self.driver(fail="selectors")
        self.assertEqual(output, ["python", "catalog", "build", "selectors"])

    def test_python_failure_drains_probes_without_reporting_success(self):
        output, calls = self.driver(fail="python")
        self.assertEqual(output, ["python"])
        self.assertIn("selectors", calls)
