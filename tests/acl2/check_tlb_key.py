"""Reject changes to the certified cache key constructors and fixes."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_tlb_key import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import call, quote


class TlbKeyTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_swapped_wrapper_arguments(self):
        changed = deepcopy(self.fixture)
        body = changed["definitions"][0][1]
        body[1], body[2] = body[2], body[1]
        with self.assertRaisesRegex(ValueError, "fast translated body digest"):
            generate(changed)

    def test_swapped_canonical_formals(self):
        changed = deepcopy(self.fixture)
        formals = changed["definitions"][1][0][2]
        formals[0], formals[1] = formals[1], formals[0]
        with self.assertRaisesRegex(ValueError, "key translated body digest"):
            generate(changed)

    def test_changed_bit_fallback(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][-1] = quote(1)
        with self.assertRaisesRegex(ValueError, "bitFix translated body digest"):
            generate(changed)

    def test_changed_vpn_width(self):
        changed = deepcopy(self.fixture)
        signature, _ = changed["definitions"][4]
        changed["definitions"][4][1] = call("ACL2:LOGHEAD$INLINE", quote(35), signature[2][0])
        with self.assertRaisesRegex(ValueError, "vpnFix translated body digest"):
            generate(changed)

    def test_missing_off_guard_case(self):
        changed = deepcopy(self.fixture)
        changed["observations"].pop()
        with self.assertRaisesRegex(ValueError, "TLB key fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
