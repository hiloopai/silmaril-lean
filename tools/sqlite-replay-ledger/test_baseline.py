"""The frozen baseline inputs and milestone locks the strict replay reads.

`replay.py` refuses to run when a baseline input differs from the audit revision. This test
makes the same check without Docker or Lean, so a pull request learns of it in seconds. It
needs the baseline revision in the local Git object store.
"""

import json
import unittest

import replay


class BaselineTest(unittest.TestCase):
    def test_baseline_inputs_match_the_audit_revision(self):
        config = replay.read(replay.HERE / "baseline.json")
        self.assertEqual(config["revision"], replay.BASELINE)
        self.assertTrue(config["inputs"])
        replay.baseline_inputs(config["inputs"])

    def test_locks_are_json_objects(self):
        for name in ("baseline.json", "first-milestone.json", "second-milestone.json"):
            with self.subTest(name=name):
                self.assertIsInstance(json.loads((replay.HERE / name).read_text(encoding="utf-8")), dict)


if __name__ == "__main__":
    unittest.main()
