"""Offline unit tests for tests/jq/oracle.py (Python 3 stdlib only, no jq binary needed)."""

from __future__ import annotations

import base64
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ORACLE = HERE / "oracle.py"

sys.path.insert(0, str(HERE))
import oracle  # noqa: E402


class TestJqOracleSuite(unittest.TestCase):
    def test_verify_fixtures_offline(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(ORACLE), "verify-fixtures"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        self.assertIn("OK: verified", proc.stdout)

    def test_select_profiles_respect_claim_boundaries(self) -> None:
        q_recs = oracle.load_selected_records("lean-query-core", None, None)
        self.assertGreater(len(q_recs), 50)
        for r in q_recs:
            self.assertEqual(r["suite"], "query")
            self.assertEqual(r["lean_claims"]["query_core"], "claimed")

        c_recs = oracle.load_selected_records("lean-cli-jsoncodec", None, None)
        self.assertGreater(len(c_recs), 50)
        for r in c_recs:
            self.assertEqual(r["suite"], "cli")
            self.assertEqual(r["lean_claims"]["cli_jsoncodec"], "claimed")
            self.assertIn(r["lean_claims"]["cli_spec"], ("claimed", "parameterized"))

        both_recs = oracle.load_selected_records("lean-cli-and-query-core", None, None)
        self.assertGreater(len(both_recs), 100)
        for r in both_recs:
            self.assertNotEqual(r["lean_claims"]["query_core"], "diverges")
            self.assertNotEqual(r["lean_claims"]["query_core"], "unsupported")
            self.assertNotEqual(r["lean_claims"]["cli_jsoncodec"], "diverges")
            self.assertNotEqual(r["lean_claims"]["cli_jsoncodec"], "unsupported")

        div_recs = oracle.load_selected_records("upstream-divergent", None, None)
        unsup_recs = oracle.load_selected_records("upstream-unsupported", None, None)
        self.assertGreater(len(div_recs), 0)
        self.assertGreater(len(unsup_recs), 0)

    def test_diff_bridge_protocol_pass_and_fail(self) -> None:
        """Verify the silmaril.jq.diff.req.v1 / res.v1 JSONL bridge end-to-end."""
        mock_runner_code = """
import base64, json, sys
from pathlib import Path
fixtures = {}
for name in ("query.jsonl", "cli.jsonl"):
    for line in (Path(sys.argv[1]) / name).read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        fixtures[r["id"]] = r
mode = sys.argv[2]
for line in sys.stdin:
    req = json.loads(line)
    assert req["schema"] == "silmaril.jq.diff.req.v1"
    rec = fixtures[req["id"]]
    obs = rec["observable"]
    out_b = obs["stdout"]["utf8"].encode("utf-8") if "utf8" in obs["stdout"] else base64.b64decode(obs["stdout"]["b64"])
    err_b = b"synthetic lean error\\n" if obs["stderr_nonempty"] else b""
    rc = obs["exit_code"]
    if mode == "fail_first" and req["id"] == "q.id.null":
        out_b = b"wrong\\n"
    res = {
        "schema": "silmaril.jq.diff.res.v1",
        "id": req["id"],
        "exit_code": rc,
        "stdout_b64": base64.b64encode(out_b).decode("ascii"),
        "stderr_b64": base64.b64encode(err_b).decode("ascii"),
        "stderr_class": obs["stderr_class"],
        "status": "ok",
    }
    print(json.dumps(res))
"""
        with tempfile.TemporaryDirectory(prefix="jq-bridge-test-") as td:
            runner_py = Path(td) / "mock_runner.py"
            runner_py.write_text(mock_runner_code, encoding="utf-8")

            # Passing run in class stderr mode (synthetic stderr text differs from jq C text,
            # but stderr_nonempty and stderr_class match).
            p_ok = subprocess.run(
                [
                    sys.executable,
                    str(ORACLE),
                    "diff",
                    "--profile",
                    "lean-query-core",
                    "--stderr-mode",
                    "class",
                    "--runner",
                    sys.executable,
                    str(runner_py),
                    str(HERE / "fixtures"),
                    "pass",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_ok.returncode, 0, msg=p_ok.stderr + p_ok.stdout)
            self.assertIn("failed=0", p_ok.stdout)
            self.assertIn("not a proof of full CLI or language conformance", p_ok.stdout)

            # Failing run detects stdout mismatch cleanly.
            p_fail = subprocess.run(
                [
                    sys.executable,
                    str(ORACLE),
                    "diff",
                    "--profile",
                    "lean-query-core",
                    "--stderr-mode",
                    "class",
                    "--runner",
                    sys.executable,
                    str(runner_py),
                    str(HERE / "fixtures"),
                    "fail_first",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_fail.returncode, 1)
            self.assertIn("FAIL q.id.null", p_fail.stderr)


if __name__ == "__main__":
    unittest.main()
