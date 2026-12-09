"""Reject changes to the certified address continuation and its inputs."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_segment_interval import FIXTURE, SOURCE, compatibility_continuation, generate, read_pinned
from check_status_accessors import quote, sym


def subforms(body):
    if isinstance(body, list) and body:
        yield body
        for child in body:
            yield from subforms(child)


class SegmentIntervalTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_swapped_bounds_slots(self):
        changed = deepcopy(self.fixture)
        _, body = compatibility_continuation(*changed["definitions"][0])
        slots = [form for form in subforms(body) if form[0] == sym("ACL2", "MV-NTH")]
        self.assertEqual([form[1] for form in slots], [quote(0), quote(1), quote(2)])
        slots[1][1], slots[2][1] = slots[2][1], slots[1][1]
        with self.assertRaisesRegex(ValueError, "EA-TO-LA.* translated body"):
            generate(changed)

    def test_final_byte_offset(self):
        changed = deepcopy(self.fixture)
        _, body = compatibility_continuation(*changed["definitions"][0])
        offset, = (form for form in subforms(body) if form == quote(-1))
        offset[1] = 0
        with self.assertRaisesRegex(ValueError, "EA-TO-LA.* translated body"):
            generate(changed)

    def test_wrong_narrowing_width(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][1][1][1] = quote(64)
        with self.assertRaisesRegex(ValueError, "N32.* translated body"):
            generate(changed)

    def test_missing_native_result(self):
        changed = dict(self.fixture, observations=self.fixture["observations"][:-1])
        with self.assertRaisesRegex(ValueError, "segment-interval fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
