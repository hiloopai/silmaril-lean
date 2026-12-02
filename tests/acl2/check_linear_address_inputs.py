"""Reject mutations of the shared pinned address-normalization prefix."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_linear_address_inputs import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class LinearAddressInputsTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_parent_digest(self):
        changed = deepcopy(self.fixture)
        changed["parents"][1][1] = changed["parents"][0][1]
        with self.assertRaisesRegex(ValueError, "WITHOUT-TLB translated body"):
            generate(changed)

    def test_changed_signed_width(self):
        changed = deepcopy(self.fixture)
        changed["prefix"][2][1][1] = quote(64)
        with self.assertRaisesRegex(ValueError, "signed linear address actuals"):
            generate(changed)

    def test_changed_default_access(self):
        changed = deepcopy(self.fixture)
        changed["prefix"][2][0][2][1][3] = quote(sym("KEYWORD", "W"))
        with self.assertRaisesRegex(ValueError, "access kind and fallback"):
            generate(changed)

    def test_changed_continuation_state(self):
        changed = deepcopy(self.fixture)
        changed["prefix"][2][0][2][0][2][3] = sym("X86ISA", "R-W-X")
        with self.assertRaisesRegex(ValueError, "continuation arguments"):
            generate(changed)

    def test_changed_member_tail(self):
        changed = deepcopy(self.fixture)
        changed["member"][1][3][3][2][0] = sym("COMMON-LISP", "CAR")
        with self.assertRaisesRegex(ValueError, "MEMBER-EQUAL translated body"):
            generate(changed)

    def test_missing_off_guard_observation(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "linear address inputs fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
