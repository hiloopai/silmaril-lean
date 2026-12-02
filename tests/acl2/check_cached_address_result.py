"""Reject mutations of the pinned cached-address result."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_cached_address_result import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class CachedAddressResultTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_parent_digest(self):
        changed = deepcopy(self.fixture)
        changed["parent"][1] = "0" * 64
        with self.assertRaisesRegex(ValueError, "translation body digest"):
            generate(changed)

    def test_changed_address_width(self):
        changed = deepcopy(self.fixture)
        changed["projection"][1][2][2][1][1] = quote(13)
        with self.assertRaisesRegex(ValueError, "cache result branch"):
            generate(changed)

    def test_changed_returned_state(self):
        changed = deepcopy(self.fixture)
        changed["projection"][1][2][2][2][1] = sym("X86ISA", "TLB-ENTRY")
        with self.assertRaisesRegex(ValueError, "cache result branch"):
            generate(changed)

    def test_changed_miss(self):
        changed = deepcopy(self.fixture)
        changed["projection"][1][3] = quote(sym("COMMON-LISP", "NIL"))
        with self.assertRaisesRegex(ValueError, "cache result branch"):
            generate(changed)

    def test_missing_zero_truthy_entry(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][3]
        with self.assertRaisesRegex(ValueError, "cached-address result fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
