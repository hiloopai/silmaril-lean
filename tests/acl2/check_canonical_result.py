"""Reject changes to the 64-bit finalizer's pinned branch, predicate and cases."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_canonical_result import FIXTURE, SOURCE, finalizer, generate, interval, read_pinned
from check_status_accessors import quote, sym


class CanonicalResultTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())["definitions"][0]

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_mode(self):
        sig, body = deepcopy(self.parent)
        body[1][2] = quote(1)
        with self.assertRaisesRegex(ValueError, "64-bit discriminator"):
            finalizer(sig, body)

    def test_shadowed_address(self):
        sig, body = deepcopy(self.parent)
        body[2][0][1][0] = sym("ACL2", "LIN-ADDR")
        with self.assertRaisesRegex(ValueError, "64-bit finalizer binder"):
            finalizer(sig, body)

    def test_narrower_canonical_width(self):
        changed = deepcopy(self.fixture)
        changed["canonical"][1][1] = quote(47)
        with self.assertRaisesRegex(ValueError, "canonical translated body"):
            generate(changed)

    def test_missing_boundary_case(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "canonical-result fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
