import importlib.util
import os
import re
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_targets", HERE / "ci-targets.py")
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)

# The original scoped list that exceeded the prove client's argv limit.
PR942 = (HERE / "testdata" / "ci-targets-942.txt").read_text().split()


class ChunkTests(unittest.TestCase):
    def test_empty_and_short_lists(self):
        self.assertEqual(list(ci.chunks([])), [])
        self.assertEqual(list(ci.chunks(["+Example", "tool"])), ["+Example tool"])

    def test_exact_limit_and_split_at_target(self):
        self.assertEqual(list(ci.chunks(["abc", "de", "f"], limit=6)), ["abc de", "f"])

    def test_utf8_bytes_counted(self):
        self.assertEqual(list(ci.chunks(["é", "x"], limit=3)), ["é", "x"])
        with self.assertRaises(ValueError):
            list(ci.chunks(["éé"], limit=3))

    def test_cli_reconstructs_oversized_scope_in_bash(self):
        source = " ".join(PR942)
        self.assertGreater(len(source), ci.LIMIT)
        transported = subprocess.check_output(
            [sys.executable, str(HERE / "ci-targets.py"), source], text=True
        ).splitlines()
        self.assertGreater(len(transported), 1)
        self.assertTrue(all(len(part.encode("utf-8")) <= ci.LIMIT for part in transported))
        reconstructed = subprocess.check_output(
            ["bash", "-c", 'printf "%s" "$*"', "check", *transported], text=True
        )
        self.assertEqual(reconstructed, source)


def recipe_lines(plan):
    """The plan's lines without make's "Nothing to be done" notes, which a parallel `make -n`
    prints for a goal or not depending on whether another goal's line started meanwhile."""
    return [line for line in plan.splitlines() if not NOTHING_TO_DO.match(line)]


NOTHING_TO_DO = re.compile(r"^g?make(\[\d+\])?: Nothing to be done for '[^']*'\.$")


class MakeScopeTests(unittest.TestCase):
    ROOT = "+Silmaril.Logic.ATP.LRAT.Examples"

    def check_plan(self, targets, *, fragment=None):
        files = [] if fragment is None else ["-f", "Makefile", "-f", "-"]
        return subprocess.check_output(
            ["make", "-n", "--no-print-directory", *files,
             f"SHELL={HERE / 'check-build-targets.sh'}", "LAKE=:", "PYTHON=:",
             f"CHECK_TARGETS={targets}", "CHECK_BUILD_TARGETS=", "check"],
            cwd=HERE.parent, input=fragment, text=True,
        )

    def test_ordinary_check_builds_build_only_root(self):
        plan = self.check_plan(self.ROOT)
        self.assertIn(f'elif [ -n "{self.ROOT}" ]; then', plan)
        self.assertIn(f": build --wfail {self.ROOT}", plan)

    def test_verified_handoff_shares_the_check_recipe(self):
        ordinary = self.check_plan(self.ROOT)
        hosted = self.check_plan(self.ROOT, fragment=ci.PROVE_CHECK_MAKEFILE)
        expected = ordinary.replace(f'elif [ -n "{self.ROOT}" ]; then', 'elif [ -n "" ]; then')
        expected = expected.replace(f": build --wfail {self.ROOT};", ": build --wfail ;")
        self.assertCountEqual(recipe_lines(hosted), recipe_lines(expected))

    def test_empty_scope_runs_source_checks_without_building(self):
        plan = self.check_plan("")
        self.assertIn("scripts/check-layout.sh", plan)
        self.assertIn('elif [ -n "" ]; then', plan)
        with self.assertRaisesRegex(ValueError, "source-only make check"):
            ci.run_prove_checks([], 2)

    def test_group_build_is_in_prebuild_and_direct_invocation(self):
        scope = "+Silmaril.SSA.RVSDG.Theta.Thms"
        additional_root = "+Silmaril.SSA.RVSDG.Theta.Petri.Thms"
        group = "check-runtime-rvsdg"
        plan = self.check_plan(scope)
        self.assertIn(f": {scope} {additional_root} && : env lean ", plan)
        self.assertIn("tests/ssa/RVSDGTheta.lean", plan)
        targets = subprocess.check_output(
            [str(HERE / "check-build-targets.sh"), group],
            cwd=HERE.parent, env={**os.environ, "CHECK_TARGETS": scope}, text=True,
        ).splitlines()
        standalone = subprocess.check_output(
            ["make", "-n", group, f"CHECK_TARGETS={scope}"], cwd=HERE.parent, text=True,
        )
        self.assertIn(additional_root, targets)
        self.assertIn(f"build --wfail {scope} {additional_root} &&", standalone)

    def test_prebuilt_is_not_a_make_goal(self):
        result = subprocess.run(["make", "-n", "check-prebuilt"], cwd=HERE.parent,
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("No rule to make target 'check-prebuilt'", result.stderr)


if __name__ == "__main__":
    unittest.main()
