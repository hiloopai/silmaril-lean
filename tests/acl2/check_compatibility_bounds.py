"""Reject changes to the pinned compatibility bounds and their source call site."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_compatibility_bounds import FIXTURE, SOURCE, generate, project_continuation, read_pinned, wide
from check_status_accessors import quote, sym


class CompatibilityBoundsTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())
    parent = wide.interval.read_pinned(wide.interval.FIXTURE.read_bytes())["definitions"][0]

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_hidden_base_key(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][1] = quote(sym("KEYWORD", "SEG-HIDDEN-LIMIT"))
        with self.assertRaisesRegex(ValueError, r"SEG-HIDDEN-BASEI\$A translated body"):
            generate(changed)

    def test_changed_data_e_bit(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][4][1][0][2][3] = quote(10)
        with self.assertRaisesRegex(ValueError, r"ATTRIBUTESBITS->E\$INLINE translated body"):
            generate(changed)

    def test_changed_data_fix_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][5][1][1] = quote(32)
        with self.assertRaisesRegex(ValueError, "ATTRIBUTESBITS-FIX translated body"):
            generate(changed)

    def test_changed_continuation_mode(self):
        sig, raw = deepcopy(self.parent)
        raw[3][2][3][1][1] = quote(0)
        with self.assertRaisesRegex(ValueError, "compatibility bounds call"):
            project_continuation(sig, raw)

    def test_missing_native_observation(self):
        changed = dict(self.fixture, continuationCases=self.fixture["continuationCases"][:-1])
        with self.assertRaisesRegex(ValueError, "compatibility bounds fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
