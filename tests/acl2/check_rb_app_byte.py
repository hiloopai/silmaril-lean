"""Reject mutations of the pinned ACL2 application-view byte read."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_rb_app_byte import FIXTURE, SOURCE, generate, project_rb, read_pinned
from check_status_accessors import quote, sym


class AppByteReadTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_rml08_count(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][0][1][1] = quote(2)
        with self.assertRaisesRegex(ValueError, "RML08 translated body"):
            generate(changed)

    def test_swapped_rb_arguments(self):
        sig, raw = deepcopy(self.fixture["definitions"][1])
        raw[2], raw[3] = raw[3], raw[2]
        with self.assertRaisesRegex(ValueError, "RB lambda actuals"):
            project_rb(sig, raw)

    def test_changed_empty_read_value(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][0][2][2][2][1] = quote(1)
        with self.assertRaisesRegex(ValueError, "RB-1 translated body"):
            generate(changed)

    def test_changed_virtual_error_symbol(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][3][1][3][1] = quote(sym("X86ISA", "RB-1"))
        with self.assertRaisesRegex(ValueError, r"RVM08\$INLINE translated body"):
            generate(changed)

    def test_changed_index_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][1][1] = quote(47)
        with self.assertRaisesRegex(ValueError, r"N48\$INLINE translated body"):
            generate(changed)

    def test_missing_bad_tail_observation(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "RB application-view fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
