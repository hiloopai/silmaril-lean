"""Check the marking source and reject setter and writer-call mutations."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_pml4_marking import ENTRY, FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote


class Pml4MarkingTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_original_writer_pin(self):
        changed = deepcopy(self.fixture)
        changed["writer"][1] = changed["parent"][1]
        with self.assertRaisesRegex(ValueError, "physical writer digest"):
            generate(changed)

    def test_missing_writer_call(self):
        changed = deepcopy(self.fixture)
        changed["calls"].pop()
        with self.assertRaisesRegex(ValueError, "two PML4 marking calls"):
            generate(changed)

    def test_wrong_writer_state(self):
        changed = deepcopy(self.fixture)
        changed["calls"][0][-1] = ENTRY
        with self.assertRaisesRegex(ValueError, "two PML4 marking calls"):
            generate(changed)

    def test_wrong_setter_offset(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][5][1][0][2][0][2][-1] = quote(6)
        with self.assertRaisesRegex(ValueError, "body digest"):
            generate(changed)

    def test_wrong_setter_literal(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][1][0][2][1] = quote(0)
        with self.assertRaisesRegex(ValueError, "body digest"):
            generate(changed)


if __name__ == "__main__":
    unittest.main()
