"""Reject wrong translated buffer operations and record-fix branches."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_peripheral_tty import FIXTURE, check
from check_status_accessors import NIL, quote


class PeripheralTTYTests(unittest.TestCase):
    def setUp(self):
        self.document = json.loads(FIXTURE.read_bytes())

    def test_pinned(self):
        check(self.document)

    def test_read_argument_binder(self):
        body = self.document["definitions"][0][1]
        body[0][1].reverse()
        with self.assertRaisesRegex(ValueError, "READ-TTY translated body"):
            check(self.document)

    def test_write_body(self):
        self.document["definitions"][1][1] = quote(NIL)
        with self.assertRaisesRegex(ValueError, "WRITE-TTY translated body"):
            check(self.document)

    def test_wrong_field_key(self):
        self.document["fix_cases"][0][1] = deepcopy(self.document["fix_cases"][1][1])
        with self.assertRaisesRegex(ValueError, "TTY-IN fix key"):
            check(self.document)

    def test_identity_fix(self):
        signature, _, _ = self.document["fix_cases"][1]
        self.document["fix_cases"][1][2] = signature[2][1]
        with self.assertRaisesRegex(ValueError, "TTY-OUT selected fix"):
            check(self.document)


if __name__ == "__main__":
    unittest.main()
