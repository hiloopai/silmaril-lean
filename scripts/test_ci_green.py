import importlib.util
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location("ci_green", Path(__file__).with_name("check-ci-green.py"))
ci_green = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci_green)

LANES = ("lean", "probes", "environments", "rust", "project", "wast-oracle", "wax-conformance")


def run(selected=(), *, queued=False):
    routes = {name: "true" if name in selected else "false" for name in LANES}
    routes["wax-full-text"] = "true" if queued else "false"
    if not queued:
        routes["lean-path"] = routes["lean"]
    needs = {name: {"result": "success"} for name in ("helpers", "result", "time-budget")}
    needs["changes"] = {"result": "success", "outputs": routes}
    for name in LANES:
        needs[name] = {"result": "success" if name in selected else "skipped"}
    return needs


class VerdictTest(unittest.TestCase):
    def failures(self, needs, event="pull_request", *, seed=False):
        return ci_green.verdict(needs, event, seed)[1]

    def test_docs_only_and_lean_only(self):
        self.assertEqual(self.failures(run()), [])
        self.assertEqual(self.failures(run(("lean",))), [])

    def test_selected_lane_must_succeed(self):
        for result in ("failure", "cancelled", "timed_out", "skipped"):
            with self.subTest(result=result):
                needs = run(("lean",))
                needs["lean"]["result"] = result
                self.assertIn(f"lean: {result} (required)", self.failures(needs))

    def test_irrelevant_lane_cannot_hide_a_failed_run(self):
        needs = run()
        needs["rust"]["result"] = "failure"
        self.assertIn("rust: failure (out of scope)", self.failures(needs))

    def test_failed_routing_and_invalid_flags(self):
        needs = run()
        needs["changes"]["result"] = "failure"
        self.assertIn("changes: failure (required)", self.failures(needs))
        for flag in ("lean-path", "wax-full-text", "rust"):
            with self.subTest(flag=flag):
                needs = run()
                del needs["changes"]["outputs"][flag]
                self.assertIn(f"missing or invalid route for {flag}", self.failures(needs))
                needs["changes"]["outputs"][flag] = ""
                self.assertIn(f"missing or invalid route for {flag}", self.failures(needs))

    def test_always_required_jobs(self):
        for name in ("changes", "helpers", "result", "time-budget"):
            for result in ("failure", "cancelled", "timed_out", "skipped", "missing"):
                with self.subTest(name=name, result=result):
                    needs = run()
                    if result == "missing":
                        del needs[name]
                    else:
                        needs[name]["result"] = result
                    self.assertIn(f"{name}: {result} (required)", self.failures(needs))

    def test_dispatch_forces_lanes_and_preserves_seed_exemption(self):
        needs = run(LANES)
        needs["changes"]["outputs"]["rust"] = "false"
        self.assertEqual(self.failures(needs, "workflow_dispatch"), [])
        needs["time-budget"]["result"] = "skipped"
        self.assertIn("time-budget: skipped (required)", self.failures(needs, "workflow_dispatch"))
        self.assertEqual(self.failures(needs, "workflow_dispatch", seed=True), [])
        needs["rust"]["result"] = "skipped"
        self.assertIn("rust: skipped (required)", self.failures(needs, "workflow_dispatch", seed=True))
        needs["time-budget"]["result"] = "failure"
        self.assertIn(
            "time-budget: failure (manual seed exemption)", self.failures(needs, "workflow_dispatch", seed=True)
        )

    def test_merge_group_checks_full_tree(self):
        needs = run(LANES, queued=True)
        self.assertEqual(self.failures(needs, "merge_group"), [])
        needs["changes"]["outputs"]["wax-full-text"] = "false"
        needs["changes"]["outputs"]["rust"] = "false"
        needs["rust"]["result"] = "skipped"
        self.assertEqual(
            self.failures(needs, "merge_group"),
            ["merge group did not select rust", "merge group did not select wax-full-text", "rust: skipped (required)"],
        )


if __name__ == "__main__":
    unittest.main()
