"""Reject changes to the pinned mode, selector and reader fixture."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_address_mode_dispatch import FIXTURE, SOURCE, generate, interval, project_dispatch, read_pinned
from check_status_accessors import quote, sym


class AddressModeDispatchTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())["definitions"][0]

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_compatibility_mode(self):
        sig, body = deepcopy(self.parent)
        body[3][1][2] = quote(2)
        with self.assertRaisesRegex(ValueError, "compatibility branch"):
            project_dispatch(sig, body)

    def test_swapped_visible_field(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][1][1][1] = quote(sym("KEYWORD", "SEG-HIDDEN-ATTR"))
        with self.assertRaisesRegex(ValueError, "SEG-VISIBLEI.* translated body"):
            generate(changed)

    def test_wrong_numeric_equality(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][0] = sym("COMMON-LISP", "EQL")
        with self.assertRaisesRegex(ValueError, "= translated body"):
            generate(changed)

    def test_missing_selector_case(self):
        changed = dict(self.fixture, dispatchCases=self.fixture["dispatchCases"][:-1])
        with self.assertRaisesRegex(ValueError, "address dispatch fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
