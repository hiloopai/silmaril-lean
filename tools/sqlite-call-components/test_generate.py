import copy
from pathlib import Path
import unittest

from generate import check_boundary, generate, load_evidence, load_graph, read_json


FIXTURES = Path(__file__).resolve().parent / "fixtures"


class ComponentChecks(unittest.TestCase):
    def setUp(self):
        self.input = read_json(FIXTURES / "graph.value.json")
        self.metadata = read_json(FIXTURES / "graph.evidence.json")
        self.graph = load_graph(self.input)
        self.evidence = load_evidence(self.graph, self.metadata)
        self.values, self.report = generate(self.graph, self.evidence, with_slices=True)

    def payload(self, name):
        return self.values[name][1]

    def test_mixed_cut_preserves_listed_and_wildcard_rows(self):
        _, _, _, members, exports, imports = self.payload("varint")
        self.assertEqual(members, ["varint-a", "varint-b"])
        self.assertEqual({tuple(row[1:]) for row in exports}, {
            ("varint-a", "host-client", "enter"),
            ("varint-a", "parse", "dispatch"),
            ("varint-a", "vm", "enter"),
        })
        self.assertTrue(all(name.startswith("export/") for name, *_ in exports))
        self.assertEqual({tuple(row[1:]) for row in imports}, {
            ("varint-a", "dispatch", "bt"),
            ("varint-a", "dispatch", None),
            ("varint-a", "read", "bytes"),
        })
        report = self.report["components"]["varint"]
        self.assertEqual(report["boundaryInGraph"], "open")
        self.assertEqual({tuple(row[1:]) for row in report["openIngress"]}, {
            ("parse", "dispatch"), ("vm", "dispatch"), ("opaque", "unknown-site"),
        })
        metrics = report["metrics"]
        self.assertEqual([metrics[name] for name in ("finiteIncoming", "finiteOutgoing",
                          "openListedIncoming", "openListedOutgoing", "openOutboundSites")],
                         [2, 1, 1, 1, 1])
        self.assertEqual(metrics["measuredInstructions"], 30)
        self.assertEqual(self.report["components"]["btree"]["boundaryInGraph"], "open")

    def test_named_api_observed_ingress_and_import_kinds(self):
        *_, exports, imports = self.payload("vdbe")
        report = self.report["components"]["vdbe"]
        self.assertEqual(report["apiEntries"], [
            ["api/sqlite3_step", "vm", None, None], ["api/sqlite3_step_alias", "vm", None, None],
        ])
        self.assertEqual([row[1:] for row in report["observedIncomingPorts"]],
                         [["vm", "host-client", "enter"]])
        self.assertEqual(exports, sorted(report["apiEntries"] + report["observedIncomingPorts"]))
        kinds = {target: report["outboundObligations"][name]["targetKind"]
                 for name, _, _, target in imports}
        self.assertEqual(kinds, {None: "unknown", "plt-open": "plt", "host-callback": "external",
                                 "varint-a": "function", "bt": "function"})
        self.assertEqual(self.report["components"]["vfs"]["metrics"]["importEffectFamilies"],
                         ["filesystem"])

    def test_hierarchy_and_overlapping_views(self):
        self.assertEqual(self.report["coverage"]["ownedNodes"], 15)
        self.assertEqual(len(self.payload("sqlite")[3]), 15)
        self.assertEqual(self.report["coverage"]["unclassifiedNodes"],
                         {"ambiguous": ["builtins", "vdbe"], "opaque": []})
        self.assertEqual(self.report["coverage"]["outsideOwnershipCallers"], ["host-client"])
        nonowners = {"host-client", "plt-open", "host-callback"}
        self.assertEqual(self.graph.labels.keys() - self.report["ownerByNode"].keys(), nonowners)
        self.assertEqual(set(self.payload("query-path")[3]) & set(self.payload("persistence-path")[3]),
                         {"varint-a", "varint-b", "bytes", "bt"})
        self.assertEqual(self.report["components"]["query-path"]["viewKind"], "overlapping-slice")
        self.assertIsNone(self.payload("persistence-path")[2])
        values, _ = generate(self.graph, self.evidence, with_slices=False)
        self.assertNotIn("query-path", values)

    def test_order_independent_identity_and_output(self):
        _, nodes, sites = self.input[1]
        nodes.reverse()
        sites.reverse()
        for site in sites:
            site[4].reverse()
        for field in ("apiEntries", "externalTargets", "instructionCounts"):
            self.metadata[field].reverse()
        graph = load_graph(self.input)
        self.assertEqual(graph.id, self.graph.id)
        self.assertEqual(generate(graph, load_evidence(graph, self.metadata), with_slices=True),
                         (self.values, self.report))

    def test_cut_checker_rejects_dropped_frontier(self):
        report = self.report["components"]["varint"]
        _, _, _, members, _, imports = self.payload("varint")
        without_open = [row for row in imports if row[3] is not None]
        with self.assertRaisesRegex(ValueError, "boundary"):
            check_boundary(self.graph, set(members), report["apiEntries"],
                           report["observedIncomingPorts"], without_open,
                           report["openIngress"], self.evidence)
        with self.assertRaisesRegex(ValueError, "boundary"):
            check_boundary(self.graph, set(members), report["apiEntries"],
                           report["observedIncomingPorts"], imports, [], self.evidence)

    def test_finite_scope_and_no_api_evidence(self):
        self.input[1][2] = [["vm", "enter", "call", "finite", ["varint-a"]]]
        graph = load_graph(self.input)
        evidence = load_evidence(graph, {"graphId": graph.id})
        values, report = generate(graph, evidence, with_slices=False)
        self.assertFalse(report["apiEvidenceSupplied"])
        self.assertEqual(report["outOfModelIngress"], "unassessed")
        self.assertEqual(report["components"]["sqlite"]["boundaryInGraph"], "no-recorded-interface")
        self.assertEqual(report["components"]["varint"]["boundaryInGraph"], "listed-interface")
        self.assertEqual([row[1:] for row in values["vdbe"][1][5]], [["vm", "enter", "varint-a"]])

    def test_empty_id_is_distinct_from_absent_target(self):
        self.input[1][1].append(["", "empty graph ID fixture"])
        self.input[1][2].append(["vm", "", "import", "open", [""]])
        graph = load_graph(self.input)
        evidence = load_evidence(graph, {"graphId": graph.id})
        values, report = generate(graph, evidence, with_slices=False)
        imports = [row[3] for row in values["vdbe"][1][5] if row[1:3] == ["vm", ""]]
        self.assertEqual(set(imports), {"", None})
        self.assertEqual(len(imports), 2)
        self.assertTrue(any(row[1:] == ["vm", "", ""]
                            for row in report["components"]["sqlite"]["localImportObligations"]))

    def test_bad_references_and_duplicate_rows_fail(self):
        bad_site_rows = [
            ["missing-caller", "site", "call", "finite", ["vm"]],
            ["vm", "enter", "call", "finite", ["vm"]],
            ["vm", "site", "call", "open", ["missing-target"]],
            ["vm", "site", "call", "open", ["vm", "vm"]],
            ["vm", "site", "call", "closed", ["vm"]],
        ]
        for row in bad_site_rows:
            with self.subTest(row=row):
                changed = copy.deepcopy(self.input)
                changed[1][2].append(row)
                with self.assertRaises(ValueError):
                    load_graph(changed)
        self.input[1][1].append(["vm", "other symbol"])
        with self.assertRaisesRegex(ValueError, "duplicate node ID"):
            load_graph(self.input)

    def test_stale_evidence_and_external_api_fail(self):
        bad = self.metadata | {"graphId": "different-id"}
        with self.assertRaisesRegex(ValueError, "differs"):
            load_evidence(self.graph, bad)
        bad = self.metadata | {"apiEntries": [["name", "plt-open"]]}
        with self.assertRaisesRegex(ValueError, "owned nodes"):
            load_evidence(self.graph, bad)


if __name__ == "__main__":
    unittest.main()
