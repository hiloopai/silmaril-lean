"""Reject changes to the pinned translation key-input projections."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_status_accessors import quote, sym
from check_translation_key_inputs import FIXTURE, SOURCE, generate, read_pinned


class TranslationKeyInputsTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_address_width(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][0][1] = quote(47)
        with self.assertRaisesRegex(ValueError, "translated local input actuals"):
            generate(changed)

    def test_wrong_msr_index(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][1][1][1] = quote(1)
        with self.assertRaisesRegex(ValueError, "translated local input actuals"):
            generate(changed)

    def test_wrong_vpn_shift(self):
        changed = deepcopy(self.fixture)
        changed["actuals"][4][1] = quote(13)
        with self.assertRaisesRegex(ValueError, "translated local input actuals"):
            generate(changed)

    def test_wrong_rflags_field(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][1][1][1] = quote(sym("KEYWORD", "MSR"))
        with self.assertRaisesRegex(ValueError, "rflagsA translated body digest"):
            generate(changed)

    def test_wrong_nxe_offset(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][1][0][2][3] = quote(10)
        with self.assertRaisesRegex(ValueError, "nxeBit translated body digest"):
            generate(changed)

    def test_removed_zero_hit_observation(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][0]
        with self.assertRaisesRegex(ValueError, "translation key-input fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
