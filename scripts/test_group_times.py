"""Exercise a shared prerequisite and the real source group without building."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
PLAN = """
override CHECK_GROUPS := one check-source
override CHECK_RUNTIME_GROUPS := one
override CHECK_INTEGRATION_GROUPS :=
override CHECK_EXTRA_GROUPS := check-source
include {root}/Makefile
.PHONY: one common
check-source-layout one: common
common:
\t@echo ran-common
one:
\t$(call group-mark,start)
\t@echo done-one-$(MAKELEVEL)
\t$(call group-mark,end)
"""
TIMED = "check: private override group-times := yes\n"


class GroupTimes(unittest.TestCase):
    def test_parallel_phase(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "Makefile").write_text(PLAN.format(root=ROOT))
        (root / "tools").symlink_to(ROOT / "tools")
        (root / "scripts").mkdir()
        build = "scripts/check-build-targets.sh"
        (root / build).symlink_to(ROOT / build)
        for path, body in (("scripts/check-layout.sh", 'sleep .15; test -z "$FAIL"'),
                           ("node", "sleep .15; echo ran-aux")):
            stub = root / path
            stub.write_text("#!/bin/sh\n" + body + "\n")
            stub.chmod(0o755)

        def run(*args, handoff=TIMED, status=0):
            p = subprocess.run(["make", "-f", "Makefile", "-f", "-", "CHECK_JOBS=4",
                                "CHECK_TARGETS=cexplorer-export", "PYTHON=:", "LAKE=:", *args],
                               env=dict(os.environ, PATH=f"{root}:{os.environ['PATH']}"),
                               cwd=root, text=True, input=handoff, capture_output=True, timeout=15)
            self.assertEqual(p.returncode, status, p.stderr)
            self.assertNotIn("jobserver", p.stderr)
            return p.stdout, p.stderr

        out, err = run("check")
        self.assertEqual(out.splitlines().count("ran-common"), 1)
        self.assertIn("done-one-1", out)
        self.assertNotIn("warning", err)
        self.assertEqual(err.count("status=done"), 2)
        row = re.search(r"make-group check-source wall_s=([\d.]+) end_s=([\d.]+) status=done", err)
        self.assertIsNotNone(row)
        # Both delays count, even though the parent has no work of its own.
        self.assertTrue(0.25 <= float(row[1]) <= float(row[2]))
        out, err = run("check", "FAIL=yes", status=2)
        self.assertNotIn("ran-aux", out)
        self.assertIn("make-group check-source status=incomplete", err)
        self.assertIn("warning partial timings", err)
        for out, err in (run("-n", "check"), run("one"), run("check", handoff="")):
            self.assertNotIn("tools/time-check-group.py", out)
            self.assertNotIn("make-group ", err)
