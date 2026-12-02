"""Reject mutations of the certified mode-zero address projections."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_long_mode_candidate import FIXTURE, SOURCE, generate, interval, project_candidate, read_pinned
from check_status_accessors import quote


class LongModeCandidateTests(unittest.TestCase):
    fixture = read_pinned(FIXTURE.read_bytes())
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())["definitions"][0]

    def test_pinned_source(self):
        self.assertEqual(generate(self.fixture), SOURCE.read_text(encoding="utf-8"))

    def test_wrong_bounds_mode(self):
        sig, body = deepcopy(self.parent)
        body[2][1][2][1][1] = quote(1)
        with self.assertRaisesRegex(ValueError, "64-bit bounds call"):
            project_candidate(sig, body)

    def test_swapped_msr_index(self):
        changed = deepcopy(self.fixture)
        fs_msr = changed["definitions"][0][1][2][2][1]
        self.assertEqual(fs_msr[1], quote(1))
        fs_msr[1] = quote(2)
        with self.assertRaisesRegex(ValueError, "SEGMENT-BASE-AND-BOUNDS.* translated body"):
            generate(changed)

    def test_narrower_sign_extension(self):
        changed = deepcopy(self.fixture)
        changed["definitions"][2][1][1] = quote(32)
        with self.assertRaisesRegex(ValueError, "I64.* translated body"):
            generate(changed)

    def test_missing_bad_tail_observation(self):
        changed = dict(self.fixture, candidateCases=self.fixture["candidateCases"][:-1])
        with self.assertRaisesRegex(ValueError, "64-bit address candidate fixture digest"):
            read_pinned(json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
