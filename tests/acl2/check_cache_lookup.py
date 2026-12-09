"""Reject changes to the pinned logical cache read, lookup, and result."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_cache_lookup import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import call, sym


class CacheLookupTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_widened_assoc_to_atomic_entries(self):
        changed = deepcopy(self.fixture)
        body = changed["definitions"][1][1]
        body[3][1] = body[3][1][2]
        with self.assertRaisesRegex(ValueError, "honsAssocEqual translated body digest"):
            generate(changed)

    def test_swapped_lookup_arguments(self):
        changed = deepcopy(self.fixture)
        get = changed["projection"][1][1]
        get[1], get[2] = get[2], get[1]
        with self.assertRaisesRegex(ValueError, "translation cache lookup"):
            generate(changed)

    def test_wrong_reader(self):
        changed = deepcopy(self.fixture)
        changed["projection"][0][0] = sym("X86ISA", "TLB-FIX")
        with self.assertRaisesRegex(ValueError, "translation cache reader"):
            generate(changed)

    def test_wrong_reader_index(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][1][2] = call("QUOTE", 0)
        with self.assertRaisesRegex(ValueError, "tlbA translated body digest"):
            generate(changed)

    def test_wrong_returned_state(self):
        changed = deepcopy(self.fixture)
        changed["projection"][2][2][2][2][1] = sym("X86ISA", "TLB")
        with self.assertRaisesRegex(ValueError, "cache result branch"):
            generate(changed)

    def test_removed_zero_entry_case(self):
        changed = deepcopy(self.fixture)
        del changed["state_observations"][1]
        with self.assertRaisesRegex(ValueError, "cache lookup fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
