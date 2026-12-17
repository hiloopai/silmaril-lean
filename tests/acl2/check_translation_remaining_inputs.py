"""Reject changes to the remaining certified translation key-input projections."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_status_accessors import quote, sym
from check_translation_remaining_inputs import FIXTURE, SOURCE, generate, read_pinned


class TranslationRemainingInputsTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_access_default(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][0][3] = quote(sym("KEYWORD", "X"))
        with self.assertRaisesRegex(ValueError, "remaining translated input actuals"):
            generate(changed)

    def test_wrong_control_register_index(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][3][1][1] = quote(3)
        with self.assertRaisesRegex(ValueError, "remaining translated input actuals"):
            generate(changed)

    def test_wrong_cpl_branch(self):
        changed = deepcopy(self.fixture)
        cpl = changed["actuals"][4]
        cpl[2], cpl[3] = cpl[3], cpl[2]
        with self.assertRaisesRegex(ValueError, "remaining translated input actuals"):
            generate(changed)

    def test_wrong_supervisor_bit(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][5][2] = quote(0)
        with self.assertRaisesRegex(ValueError, "remaining translated input actuals"):
            generate(changed)

    def test_wrong_cr4_fix_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][7][1][1] = quote(22)
        with self.assertRaisesRegex(ValueError, "cr4Fix translated body digest"):
            generate(changed)

    def test_removed_malformed_state_observation(self):
        changed = deepcopy(self.fixture)
        changed["observations"].pop()
        with self.assertRaisesRegex(ValueError, "remaining translation input fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
