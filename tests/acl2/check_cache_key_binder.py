"""Reject changes to the pinned IA32E-LA-TO-PA key actual."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_cache_key_binder import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class CacheKeyBinderTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_parent_digest(self):
        changed = deepcopy(self.fixture)
        changed["parent"][1] = "0" * 64
        with self.assertRaisesRegex(ValueError, "translation body digest"):
            generate(changed)

    def test_swapped_constructor_arguments(self):
        changed = deepcopy(self.fixture)
        actual = changed["key_binder"][1]
        actual[1], actual[2] = actual[2], actual[1]
        with self.assertRaisesRegex(ValueError, "translated TLB key actual"):
            generate(changed)

    def test_wrong_access_package(self):
        changed = deepcopy(self.fixture)
        changed["key_binder"][1][7][1][2] = quote(sym("ACL2", "R"))
        with self.assertRaisesRegex(ValueError, "translated TLB key actual"):
            generate(changed)

    def test_wrong_access_default(self):
        changed = deepcopy(self.fixture)
        changed["key_binder"][1][7][3][3][3] = quote(2)
        with self.assertRaisesRegex(ValueError, "translated TLB key actual"):
            generate(changed)

    def test_removed_zero_hit_observation(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][0]
        with self.assertRaisesRegex(ValueError, "key binder fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
