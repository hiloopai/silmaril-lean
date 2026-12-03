"""Check the pinned field bodies and the projected PML4 call wiring."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_pml4_entry_fields import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote


class Pml4EntryFieldTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_mutated_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][6][1][0][2][2] = quote(39)
        with self.assertRaisesRegex(ValueError, "body digest"):
            generate(changed)

    def test_mutated_entry_fix(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][8][1][1] = quote(63)
        with self.assertRaisesRegex(ValueError, "body digest"):
            generate(changed)

    def test_mutated_state_projection(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][5][1] = quote(1)
        with self.assertRaisesRegex(ValueError, "state threading"):
            generate(changed)

    def test_mutated_next_order(self):
        changed = deepcopy(self.fixture)
        args = changed["actuals"][7]
        args[3], args[4] = args[4], args[3]
        with self.assertRaisesRegex(ValueError, "projected inputs"):
            generate(changed)

    def test_mutated_structure_type(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][3][1] = quote(2)
        with self.assertRaisesRegex(ValueError, "projected inputs"):
            generate(changed)


if __name__ == "__main__":
    unittest.main()
