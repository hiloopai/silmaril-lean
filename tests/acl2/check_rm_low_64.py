"""Exercise the pinned physical reader source and native observations."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_rm_low_64 import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import call, quote, sym


def change_first(term, old, replacement):
    for index, child in enumerate(term):
        if child == old:
            term[index] = replacement
            return True
        if isinstance(child, list) and change_first(child, old, replacement):
            return True
    return False


class PhysicalReadTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def mutate_body(self, reader, old, replacement, error):
        changed = deepcopy(self.fixture)
        self.assertTrue(change_first(changed["definitions"][reader][1], old, replacement))
        with self.assertRaisesRegex(ValueError, error):
            generate(changed)

    def test_rejects_byte_width_change(self):
        self.mutate_body(0, quote(8), quote(7), r"RM-LOW-32\$INLINE translated body digest")

    def test_rejects_state_change(self):
        self.mutate_body(0, call("X86ISA:MEMI", sym("X86ISA", "ADDR"), sym("X86ISA", "X86")),
                         call("X86ISA:MEMI", sym("X86ISA", "ADDR"), quote(0)), "translated body digest")

    def test_rejects_high_doubleword_offset_change(self):
        self.mutate_body(1, quote(4), quote(3), "RM-LOW-64 translated body digest")

    def test_rejects_app_view_change(self):
        self.mutate_body(1, call("NOT", call("X86ISA:APP-VIEW", sym("X86ISA", "X86"))),
                         call("X86ISA:APP-VIEW", sym("X86ISA", "X86")), "translated body digest")

    def test_rejects_removed_malformed_case(self):
        changed = deepcopy(self.fixture)
        changed["observations"].pop()
        with self.assertRaisesRegex(ValueError, "RM-LOW-64 fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
