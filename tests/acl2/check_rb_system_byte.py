"""Reject mutations of the pinned system-view RB continuation."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_rb_system_byte import FIXTURE, SOURCE, generate, project_system, read_pinned
from check_status_accessors import quote, sym


class SystemByteReadTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_zero_count_flag(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][0][1][0][2][2][1] = quote(sym("COMMON-LISP", "T"))
        with self.assertRaisesRegex(ValueError, "LAS-TO-PAS translated body"):
            generate(changed)

    def test_wrong_rb_view_actuals(self):
        sig, raw = deepcopy(self.fixture["definitions"][1])
        raw[2], raw[3] = raw[3], raw[2]
        with self.assertRaisesRegex(ValueError, "RB view actuals"):
            project_system(sig, raw)

    def test_changed_physical_state_argument(self):
        changed = deepcopy(self.fixture)
        _, raw = changed["definitions"][1]
        success = raw[0][2][3][0][2][0][2][3]
        self.assertEqual(success[1][0], sym("X86ISA", "READ-FROM-PHYSICAL-MEMORY"))
        success[1][2] = sym("X86ISA", "P-ADDRS")
        with self.assertRaisesRegex(ValueError, "RB translated body"):
            generate(changed)

    def test_missing_malformed_case(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "RB system-view fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
