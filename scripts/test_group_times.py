"""Exercise the parallel Make driver with two cheap phony groups."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
PLAN = """
override CHECK_GROUPS := one two
override CHECK_RUNTIME_GROUPS := one two
override CHECK_INTEGRATION_GROUPS :=
override CHECK_EXTRA_GROUPS :=
override MULTIPART_JSONL_CHECK :=
override LOGIC_GRAPH_CHECK :=
include {root}/Makefile
.PHONY: one two layout aux
one: layout aux
one two:
\t@test '$@' != '$(FAIL)'
\t@echo done-$@
layout aux:
\t@echo ran-$@
"""


class GroupTimes(unittest.TestCase):
    def test_full_split_groups(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for directory in ("scripts", "tools"):
            (root / directory).symlink_to(ROOT / directory)
        plan = root / "Makefile"
        plan.write_text(PLAN.format(root=ROOT))

        def make(*args, fail=False):
            p = subprocess.run(["make", "--no-print-directory", "CHECK_JOBS=4", "LAKE=:", *args],
                               cwd=root, capture_output=True, text=True, timeout=15)
            self.assertEqual(p.returncode, 2 if fail else 0, p.stderr)
            # A nested -jN resets the inherited jobserver and Make warns.
            self.assertNotIn("jobserver", p.stderr)
            return p.stdout, p.stderr

        full, _ = make("-s", "scope")
        out, err = make("check", "CHECK_TARGETS=" + full.strip())
        self.assertIn("CHECK_GROUP_BUILD=: timed-one timed-two", out)
        for dep in ("layout", "aux"):
            self.assertLess(out.index("ran-" + dep), out.index("done-one"))
        rows = re.findall(r"^make-group (one|two) wall_s=([\d.]+) end_s=([\d.]+) exit=0$", err, re.M)
        self.assertCountEqual([group for group, _, _ in rows], ["one", "two"])
        for _, wall, end in rows:
            self.assertTrue(0 <= float(wall) <= float(end))
        out, err = make("check", "FAIL=one", fail=True)
        self.assertNotIn("done-one", out)
        self.assertRegex(err, r"make-group one .* exit=2")
        for args in (("-n", "check"), ("one",), ("check", "CHECK_TARGETS=Silmaril cexplorer-export")):
            out, err = make(*args)
            self.assertNotIn("timed-one", out)
            self.assertNotIn("make-group ", err)

        plan.write_text(plan.read_text() + "two: layout\n")
        out, err = make("check")
        self.assertEqual(out.splitlines().count("ran-layout"), 1)
        self.assertNotIn("make-group ", err)
