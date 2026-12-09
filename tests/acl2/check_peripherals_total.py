"""Reject changes to the checked peripheral control flow and its input bodies."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_peripherals_total import FIXTURE, checked_export, generate, pinned_sources, read_pinned
from check_status_accessors import quote, sym


def call_sites(body, name):
    if isinstance(body, list) and body:
        if body[0] == name:
            yield body
        elif body[0] != sym("COMMON-LISP", "QUOTE"):
            for child in body:
                yield from call_sites(child, name)


class PeripheralCompositionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pins, cls.full, cls.buffers = pinned_sources()
        cls.fixture = json.loads(FIXTURE.read_bytes())

    def native(self):
        return deepcopy([*self.full, self.buffers, self.fixture["observations"]])

    def test_pinned(self):
        self.assertEqual(checked_export(self.native(), self.pins["book_sha256"]), self.fixture)

    def test_swapped_tuple_slots(self):
        native = self.native()
        first, second = call_sites(native[1], sym("ACL2", "MV-NTH"))
        first[1], second[1] = second[1], first[1]
        with self.assertRaisesRegex(ValueError, "native complete peripheral body"):
            checked_export(native, self.pins["book_sha256"])

    def test_input_marker_address(self):
        native = self.native()
        marker, = [call for call in call_sites(native[1], sym("X86ISA", "!MEMI"))
                   if call[1] == quote(1019)]
        marker[1] = quote(1018)
        with self.assertRaisesRegex(ValueError, "native complete peripheral body"):
            checked_export(native, self.pins["book_sha256"])

    def test_wrong_tty_body(self):
        native = self.native()
        native[2][0][1] = native[2][1][1]
        with self.assertRaisesRegex(ValueError, "native TTY bodies and signatures"):
            checked_export(native, self.pins["book_sha256"])

    def test_missing_observation(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "peripheral observation fixture digest"):
            read_pinned(json.dumps(changed).encode())

    def test_wrong_clock_fixture(self):
        with self.assertRaisesRegex(ValueError, "peripheral composition sources"):
            generate(dict(self.fixture, clock_sha256="0" * 64))


if __name__ == "__main__":
    unittest.main()
