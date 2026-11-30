import json
import re
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from capture import capture, read_capture
from cuts import load_presets
from export import produce
from model import digest, identity
from replay import TOOL, sources


def load(path):
    return json.loads(path.read_bytes())


class SourceGraphTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.fixture = TOOL / "fixtures/calls.c"
        self.scope = {"sources": [re.escape(str(self.fixture))]}
        self.bundle = self.out / "capture"
        capture(self.fixture, self.bundle, flags=["-DFEATURE"])

    def emit(self, name="export", **kwargs):
        directory = self.out / name
        scope = kwargs.pop("scope", self.scope)
        produce(self.bundle, directory, scope=scope, **kwargs)
        graph = load(directory / "graph.value.json")
        evidence = load(directory / "graph.evidence.json")
        cuts = load(directory / "cuts.json")
        self.assertEqual(identity(graph), evidence["graphId"])
        self.assertEqual(identity(graph), cuts["graphId"])
        return graph, evidence, cuts["cuts"]

    def test_callee_operand_and_coordinates(self):
        graph, evidence, _ = self.emit()
        data, receipt = read_capture(self.bundle)
        self.assertEqual(graph[1][0][0], digest(data))
        self.assertIn(str(self.fixture.with_suffix(".h")), receipt["inputs"])
        self.assertTrue(any("#define TWICE(" in row[1]
                            for row in load(self.bundle / "macro-history.json")))
        self.assertIn(b"#define FEATURE 1", (self.bundle / "macros.txt").read_bytes())
        nodes = {row["id"]: row for row in evidence["functions"]}
        entry = next(key for key, value in nodes.items() if value["symbol"] == "entry")
        sites = [site for site in evidence["sites"] if site["caller"] == entry]
        observations = [(nodes[s["target"]]["symbol"] if s["target"] else None, s["mode"])
                        for s in sites]
        for expected in (("accepting_callback", "finite"), ("factory", "finite"),
                         ("external", "open"), ("header_step", "open")):
            self.assertIn(expected, observations)
        self.assertEqual(observations.count(("leaf", "finite")), 4)
        self.assertEqual(observations.count((None, "open")), 4)
        macro_calls = [s for s in sites if s["target"] and nodes[s["target"]]["symbol"] == "leaf"]
        self.assertEqual(macro_calls[0]["location"]["source"], macro_calls[1]["location"]["source"])
        self.assertNotEqual(macro_calls[0]["location"]["offset"], macro_calls[1]["location"]["offset"])
        for s in sites:
            self.assertEqual(s["id"].split(":")[1], f"{s['location']['offset']:016x}")
        imports = [n for n in nodes.values() if n["symbol"] == "external"]
        self.assertEqual(imports[0]["link_name"], "external_link_name")
        self.assertEqual(nodes[entry]["effects"]["observed"]["indirect-call"], 4)
        self.assertEqual(nodes[entry]["effects"]["observed"]["nonlocal-object-reference"], 1)
        self.assertEqual(nodes[entry]["effects"]["proved"], [])
        self.assertEqual(nodes[entry]["effects"]["unknown"], ["runtime-effects"])

    def test_scope_boundaries_and_named_ports(self):
        graph, evidence, cuts = self.emit(scope={**self.scope, "include": ["entry|fixture"]},
                                          presets={"one": {"symbol": "entry"}})
        _, (_, nodes, sites) = graph
        ids = dict((label, key) for key, label in nodes)
        roles = {row["symbol"]: row["role"] for row in evidence["functions"]}
        self.assertEqual(roles["leaf"], "excluded-definition")
        self.assertTrue(all(row[0] != ids["leaf"] for row in sites))
        self.assertTrue(any(row[3:] == ["open", [ids["leaf"]]] for row in sites))
        self.assertTrue(any(row["caller"] == ids["leaf"] and row["target"] == ids["entry"]
                            for row in evidence["excludedIngress"]))
        self.assertTrue(evidence["excludedOpenIngress"])
        cut = cuts["one"]
        self.assertEqual(cut["members"], [ids["entry"]])
        self.assertTrue(any(port.get("target") == ids["leaf"] and port["role"] == "import"
                            for port in cut["ports"]))
        self.assertTrue(any(port["role"] == "open-egress" for port in cut["ports"]))
        self.assertTrue(cut["excludedIngress"])
        self.assertTrue(cut["excludedOpenIngress"])
        self.assertIn({"name": "api/fixture", "role": "api", "target": ids["fixture"]},
                      cuts["scope"]["ports"])

    def test_independent_policies_and_replay(self):
        default, _, _ = self.emit()
        _, evidence, _ = self.emit("unknown", effects="unknown")
        open_graph, _, _ = self.emit("open", edges="open-direct")
        self.assertTrue(all(site[3] == "open" for site in open_graph[1][2]))
        self.assertEqual([row[4] for row in default[1][2]], [row[4] for row in open_graph[1][2]])
        self.assertEqual(identity(default), evidence["graphId"])
        self.assertNotEqual(default[1][0][1], open_graph[1][0][1])
        self.assertEqual(default[1][0][2], open_graph[1][0][2])
        self.assertTrue(all(row["effects"]["observed"] == {}
                            for row in evidence["functions"] if row["role"] == "selected"))
        self.emit("again")
        for path in (self.out / "export").iterdir():
            self.assertEqual(path.read_bytes(), (self.out / "again" / path.name).read_bytes())

    def test_rejects_tampered_capture(self):
        (self.bundle / "macros.txt").write_text("tampered")
        with self.assertRaisesRegex(ValueError, "macroEnvironmentSha256"):
            read_capture(self.bundle)

    def test_presets_and_corpus_pins(self):
        self.assertEqual([r[0] for r in sources()], ["3.22.0", "3.40.1", "3.54.1"])
        self.assertIn("topology/high-fan-out", load_presets(TOOL / "presets/sqlite.json"))
        invalid = self.out / "presets.json"
        invalid.write_text('{"invalid": {"minFanOut": true}}')
        with self.assertRaisesRegex(ValueError, "invalid selector"):
            load_presets(invalid)


if __name__ == "__main__":
    unittest.main()
