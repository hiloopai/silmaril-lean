import json
import unittest
from copy import deepcopy

from replay import HERE, TOOLS, historical_file, read, verify_diagnostic_history


class DiagnosticHistoryTest(unittest.TestCase):
    def setUp(self):
        revision = read(HERE / "second-milestone.json")["revision"]
        driver = TOOLS / "sqlite-diagnostic-predicates"
        self.historical = json.loads(historical_file(revision, driver / "records.json"))
        self.historical_source = json.loads(historical_file(revision, driver / "source.json"))
        self.live = read(driver / "records.json")
        self.live_source = read(driver / "source.json")
        self.rows = self.live["profiles"]["diagnostic-gcc"]["rows"]

    def verify(self):
        verify_diagnostic_history(self.historical, self.historical_source, self.live, self.live_source)

    def test_historical_and_promoted_layouts(self):
        self.verify()
        verify_diagnostic_history(self.historical, self.historical_source,
                                  self.historical, self.historical_source)

    def test_unknown_schema(self):
        self.live["schema"] = 2
        with self.assertRaisesRegex(ValueError, "unsupported diagnostic receipt schema"):
            self.verify()

    def test_wrong_core_row_name(self):
        self.rows["other"] = self.rows.pop("isFatalError")
        with self.assertRaisesRegex(ValueError, "unexpected diagnostic row names"):
            self.verify()

    def test_missing_core_row(self):
        del self.rows["allowedOp"]
        with self.assertRaisesRegex(ValueError, "unexpected diagnostic row names"):
            self.verify()

    def test_changed_core_row(self):
        self.rows["allowedOp"]["maxRetirements"] += 1
        with self.assertRaisesRegex(ValueError, "allowedOp: historical diagnostic core row differs"):
            self.verify()

    def test_changed_promoted_extent(self):
        self.rows["countLeadingZeros"]["extent"]["symbolIndex"] += 1
        with self.assertRaisesRegex(ValueError, "countLeadingZeros: historical diagnostic candidate differs"):
            self.verify()

    def test_mixed_layout(self):
        self.live["profiles"]["diagnostic-gcc"]["deferred"] = {}
        with self.assertRaisesRegex(ValueError, "unexpected promoted diagnostic layout"):
            self.verify()

    def test_invalid_historical_deferred(self):
        self.live = deepcopy(self.historical)
        self.live_source = self.historical_source
        profile = self.live["profiles"]["diagnostic-gcc"]
        for invalid in ({}, None):
            with self.subTest(deferred=invalid):
                profile["deferred"] = invalid
                with self.assertRaisesRegex(ValueError, "unexpected diagnostic profiles or pairs"):
                    self.verify()
        del profile["deferred"]
        with self.assertRaisesRegex(ValueError, "unexpected diagnostic profiles or pairs"):
            self.verify()

    def test_changed_source_contract(self):
        self.live_source["evidence"]["functions"]["isFatalError"]["typedTreeSha256"] = "changed"
        with self.assertRaisesRegex(ValueError, "historical diagnostic source profile differs"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
