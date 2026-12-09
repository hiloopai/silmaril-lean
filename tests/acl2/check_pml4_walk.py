"""Reject drift in the PML4 body and original marking-view reader."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_pml4_walk import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import NIL, quote, sym


class Pml4WalkTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_generated_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_parent_body(self):
        changed = deepcopy(self.fixture)
        changed["parent"][1][1] = quote(NIL)
        with self.assertRaisesRegex(ValueError, "PML4 parent body digest"):
            generate(changed)

    def test_binder_reads_wrong_object(self):
        changed = deepcopy(self.fixture)
        changed["actual"][1] = quote(NIL)
        with self.assertRaisesRegex(ValueError, "original PML4 marking-view binder"):
            generate(changed)

    def test_reader_calls_wrong_wrapper(self):
        changed = deepcopy(self.fixture)
        changed["reader"][0][1][0] = sym("X86ISA", "APP-VIEW$A")
        with self.assertRaisesRegex(ValueError, "MARKING-VIEW body digest"):
            generate(changed)

    def test_reader_uses_wrong_key(self):
        changed = deepcopy(self.fixture)
        changed["reader"][1][1][1] = quote(sym("KEYWORD", "APP-VIEW"))
        with self.assertRaisesRegex(ValueError, r"MARKING-VIEW\$A body digest"):
            generate(changed)

    def test_removed_off_guard_observation(self):
        changed = deepcopy(self.fixture)
        changed["observations"].pop()
        with self.assertRaisesRegex(ValueError, "PML4 walk fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
