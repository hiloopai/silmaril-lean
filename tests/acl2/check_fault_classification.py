"""Check certified source identity and native fault-record observations."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_fault_classification import FIXTURE, SOURCE, generate, read_pinned
from check_status_accessors import quote, sym


def subforms(body):
    if isinstance(body, list) and body:
        yield body
        for child in body:
            yield from subforms(child)


class FaultClassificationTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_page_error_width(self):
        changed = deepcopy(self.fixture)
        call = next(form for form in subforms(changed["definitions"][0][1])
                    if form[0] == sym("ACL2", "UNSIGNED-BYTE-P"))
        self.assertEqual(call[1], quote(64))
        call[1] = quote(8)
        with self.assertRaisesRegex(ValueError, "PAGE-FAULT-P translated body"):
            generate(changed)

    def test_wrong_interrupt_tag_package(self):
        changed = deepcopy(self.fixture)
        tag = next(form for form in subforms(changed["definitions"][1][1])
                   if form == quote(sym("KEYWORD", "INTERRUPT")))
        tag[1] = sym("X86ISA", "INTERRUPT")
        with self.assertRaisesRegex(ValueError, "GENERAL-INTERRUPT-P translated body"):
            generate(changed)

    def test_wrong_formal(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][0][0][2][0] = sym("X86ISA", "X")
        with self.assertRaisesRegex(ValueError, "PAGE-FAULT-P translated body"):
            generate(changed)

    def test_missing_observation(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "fault-classification fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
