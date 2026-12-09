"""Reject mutations of the certified physical-memory fold and its native observations."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_physical_singleton import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


class PhysicalSingletonTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_changed_base_value(self):
        changed = deepcopy(self.fixture)
        changed["definition"][1][0][2][2] = quote(1)
        with self.assertRaisesRegex(ValueError, "physical read translated body"):
            generate(changed)

    def test_changed_memi_state(self):
        changed = deepcopy(self.fixture)
        read = changed["definition"][1][0][2][3][0][2][1]
        self.assertEqual(read[0], sym("X86ISA", "MEMI"))
        read[2] = sym("X86ISA", "P-ADDRS")
        with self.assertRaisesRegex(ValueError, "physical read translated body"):
            generate(changed)

    def test_changed_tail_argument(self):
        changed = deepcopy(self.fixture)
        recur = changed["definition"][1][0][2][3][0][2][0][2][1]
        self.assertEqual(recur[0], sym("X86ISA", "READ-FROM-PHYSICAL-MEMORY"))
        recur[1][0] = sym("COMMON-LISP", "CAR")
        with self.assertRaisesRegex(ValueError, "physical read translated body"):
            generate(changed)

    def test_missing_dotted_observation(self):
        changed = deepcopy(self.fixture)
        del changed["observations"][4]
        with self.assertRaisesRegex(ValueError, "physical read fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
