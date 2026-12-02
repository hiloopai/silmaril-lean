"""Reject changes to the pinned logical no-TLB dispatch and walk boundary."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_no_tlb_walk_boundary import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class NoTlbWalkBoundaryTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_application_view_test(self):
        changed = deepcopy(self.fixture)
        body = changed["definitions"][1][1][0][2]
        body[1] = body[1][1]
        with self.assertRaisesRegex(ValueError, "application-view dispatch"):
            generate(changed)

    def test_wrong_cr3_index(self):
        changed = deepcopy(self.fixture)
        address = changed["definitions"][1][1][0][2][2]
        access = address[0][2]
        cr3 = access[0][2]
        cr3[1][1] = quote(4)
        with self.assertRaisesRegex(ValueError, "CR3 read"):
            generate(changed)

    def test_swapped_walk_argument(self):
        changed = deepcopy(self.fixture)
        address = changed["definitions"][1][1][0][2][2]
        walk = address[0][2][0][2][0][2][0][2][1]
        walk[1], walk[2] = walk[2], walk[1]
        with self.assertRaisesRegex(ValueError, "PML4 walk actuals"):
            generate(changed)

    def test_changed_cr3_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][3][1][1] = quote(63)
        with self.assertRaisesRegex(ValueError, "cr3Fix translated body digest"):
            generate(changed)

    def test_changed_walk_identity(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][0][0] = sym("X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB-INTERNAL")
        with self.assertRaisesRegex(ValueError, "signature"):
            generate(changed)

    def test_removed_zero_flag_observation(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][4]
        with self.assertRaisesRegex(ValueError, "no-TLB walk boundary fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
