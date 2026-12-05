"""Reject mutations of the pinned persistent TLB writer and selected field fix."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_tlb_writer import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import NIL, quote, sym


class TlbWriterTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_abstract_writer_order(self):
        changed = deepcopy(self.fixture)
        wrapper = changed["definitions"][0][1]
        wrapper[1], wrapper[2] = wrapper[2], wrapper[1]
        with self.assertRaisesRegex(ValueError, "write translated body digest"):
            generate(changed)

    def test_changed_record_index(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][1][1][2] = quote(0)
        with self.assertRaisesRegex(ValueError, "writeA translated body digest"):
            generate(changed)

    def test_wrong_fix_default(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][0][2][3] = quote(NIL)
        with self.assertRaisesRegex(ValueError, "fix translated body digest"):
            generate(changed)

    def test_wrong_dispatcher_arm(self):
        changed = deepcopy(self.fixture)
        changed["branch"][2][0] = sym("ACL2", "IFIX")
        with self.assertRaisesRegex(ValueError, "selected TLB fix call"):
            generate(changed)

    def test_removed_dotted_state(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][6]
        with self.assertRaisesRegex(ValueError, "TLB writer fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
