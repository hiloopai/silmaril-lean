"""Reject changes to the pinned PML4 entry-address and first read."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_pml4_entry_address import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class Pml4EntryAddressTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_table_index_offset(self):
        changed = deepcopy(self.fixture)
        changed["helper"][1][2][1][2] = quote(38)
        with self.assertRaisesRegex(ValueError, "entry-address helper body digest"):
            generate(changed)

    def test_wrong_helper_fallback(self):
        changed = deepcopy(self.fixture)
        changed["helper"][1][3] = quote(1)
        with self.assertRaisesRegex(ValueError, "entry-address helper body digest"):
            generate(changed)

    def test_wrong_base_width(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][1][2][1] = quote(53)
        with self.assertRaisesRegex(ValueError, "PML4 first read actuals"):
            generate(changed)

    def test_wrong_read_state(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][3][2] = sym("X86ISA", "BASE-ADDR")
        with self.assertRaisesRegex(ValueError, "PML4 first read actuals"):
            generate(changed)

    def test_removed_malformed_case(self):
        changed = deepcopy(self.fixture)
        changed["observations"].pop()
        with self.assertRaisesRegex(ValueError, "PML4 entry-address fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
