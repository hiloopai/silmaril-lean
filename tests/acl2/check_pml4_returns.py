"""Check the certified PML4 projections and reject return/state mutations."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_pml4_returns import ADDR, FIXTURE, FLAG, SOURCE, STATE, generate, mv, read_pinned, triple
from check_status_accessors import call, quote, sym


def change_first(term, old, replacement):
    for index, child in enumerate(term):
        if child == old:
            term[index] = replacement
            return True
        if isinstance(child, list) and change_first(child, old, replacement):
            return True
    return False


class Pml4ReturnTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def mutate(self, branch, old, replacement, label):
        changed = deepcopy(self.fixture)
        self.assertTrue(change_first(changed["projections"][branch], old, replacement))
        with self.assertRaisesRegex(ValueError, label):
            generate(changed)

    def test_fault_tag(self):
        self.mutate(0, quote(sym("X86ISA", "PAGE-FAULT")), quote(0), "fault return")

    def test_fault_state(self):
        self.mutate(0, mv(2), mv(1), "fault return")

    def test_reread_state(self):
        self.mutate(1, call("X86ISA:RM-LOW-64", ADDR, STATE),
                    call("X86ISA:RM-LOW-64", ADDR, quote(0)), "post-PDPT return")

    def test_lower_fault_value(self):
        self.mutate(1, triple(FLAG, quote(0), STATE), triple(FLAG, quote(1), STATE), "post-PDPT return")

    def test_lower_result_state(self):
        self.mutate(1, mv(2), mv(1), "post-PDPT return")


if __name__ == "__main__":
    unittest.main()
