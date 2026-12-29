"""Reject changes to the source-checked translation cache-miss binders."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_cache_miss import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class CacheMissTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_walk_argument_order(self):
        changed = deepcopy(self.fixture)
        walk = changed["entry_branch"][3][1]
        walk[1], walk[2] = walk[2], walk[1]
        with self.assertRaisesRegex(ValueError, "walk actuals"):
            generate(changed)

    def test_changed_walk_state_index(self):
        changed = deepcopy(self.fixture)
        changed["entry_branch"][3][0][2][3][1] = quote(1)
        with self.assertRaisesRegex(ValueError, "walk result projections"):
            generate(changed)

    def test_changed_success_branch(self):
        changed = deepcopy(self.fixture)
        test = changed["entry_branch"][3][0][2][0][2]
        test[2], test[3] = test[3], test[2]
        with self.assertRaisesRegex(ValueError, "failed walk return"):
            generate(changed)

    def test_wrong_insert_state(self):
        changed = deepcopy(self.fixture)
        changed["entry_branch"][3][0][2][0][2][3][0][2][1][2] = sym("X86ISA", "TLB")
        with self.assertRaisesRegex(ValueError, "post-walk insertion"):
            generate(changed)

    def test_wrong_page_shift(self):
        changed = deepcopy(self.fixture)
        changed["entry_branch"][3][0][2][0][2][3][1][1] = quote(13)
        with self.assertRaisesRegex(ValueError, "page and original cache"):
            generate(changed)

    def test_removed_zero_flag_observation(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][4]
        with self.assertRaisesRegex(ValueError, "cache miss fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
