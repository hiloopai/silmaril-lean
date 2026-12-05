"""Reject mutations of the pinned RME08 permission gate and fallback."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_rme08_read_permission import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class ReadPermissionTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_mode_comparison(self):
        changed = deepcopy(self.fixture)
        root = changed["definitions"][0][1]
        root[1][1][0] = sym("COMMON-LISP", "=")
        with self.assertRaisesRegex(ValueError, r"RME08\$INLINE translated body"):
            generate(changed)

    def test_changed_access_keyword_package(self):
        changed = deepcopy(self.fixture)
        root = changed["definitions"][0][1]
        root[1][2][2][1][2] = quote(sym("ACL2", "R"))
        with self.assertRaisesRegex(ValueError, r"RME08\$INLINE translated body"):
            generate(changed)

    def test_changed_error_state(self):
        changed = deepcopy(self.fixture)
        sig, root = changed["definitions"][0]
        root[2][2][2][1] = sig[2][1]
        with self.assertRaisesRegex(ValueError, r"RME08\$INLINE translated body"):
            generate(changed)

    def test_changed_readable_bit(self):
        changed = deepcopy(self.fixture)
        descriptor = changed["definitions"][1][1]
        descriptor[0][2][3] = quote(2)
        with self.assertRaisesRegex(ValueError, r"ATTRIBUTESBITS->R\$INLINE translated body"):
            generate(changed)

    def test_changed_descriptor_fix_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][1] = quote(8)
        with self.assertRaisesRegex(ValueError, "ATTRIBUTESBITS-FIX translated body"):
            generate(changed)

    def test_missing_off_guard_observation(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "RME08 permission fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
