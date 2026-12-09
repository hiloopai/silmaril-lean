"""Test the session handoff using the same pinned client as the prove workflow."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import runpy
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import httpx
from hiloop_common.prove import client


driver = runpy.run_path(str(Path(__file__).with_name("ci-targets.py")))
run_prove_checks = driver["run_prove_checks"]
ROOTS = ["wasm-opt", "+Silmaril.Logic.ATP.LRAT.Examples"]
FIRST = "1111111100000001"
SECOND = "2222222200000001"


class ProveHandoffTests(unittest.TestCase):
    def handoff(self, *, targets=ROOTS, lose_session=False, fail_build_on=None):
        base = client.cid_of(b"fixture")
        posts = []

        def reply(request):
            self.assertEqual(request.method, "POST")
            path = request.url.path.removeprefix("/v1/prove")
            if path == "/sessions":
                return httpx.Response(200, json={"session": SECOND})
            _, route, session_id, kind = path.split("/")
            self.assertEqual(route, "sessions")
            posts.append((session_id, kind))
            body = json.loads(request.content)
            self.assertEqual(body["base"], base)
            if kind == "jobs":
                self.assertEqual(body["checker"], "lake-build")
                self.assertEqual(body["units"], [*targets, "+Silmaril.Machine.HDD.Thms"])
            else:
                self.assertEqual(kind, "runs")
                self.assertEqual(" ".join(body["argv"][5:]).split(), targets)
                self.assertEqual(body["argv"][4], "3")
                self.assertEqual(body["outputs"], ["build/wasm-checks.json"] if "wasm-opt" in targets else [])
                if lose_session and session_id == FIRST:
                    return httpx.Response(410)
            verdict = "fail" if kind == "jobs" and session_id == fail_build_on else "pass"
            return httpx.Response(200, json={
                "id": kind, "checker": kind, "base": base, "tree": base, "units": [],
                "changes": 0, "traceparent": "", "state": "done", "seconds": 0,
                "result": {"verdict": verdict, "units": [], "phases": {}}, "error": None,
            })

        with httpx.Client(base_url="https://prove.test/v1/prove/",
                          transport=httpx.MockTransport(reply)) as http:
            session = client.Session(http, reopens=True)
            session.use(FIRST)

            def prepared(_env, checkout, _published, checker, units):
                request = client.JobRequest(checker=checker, base=base, units=list(units))
                return session, client.Submission(request, {}, checkout.root,
                                                  SimpleNamespace(files={}), checkout.commit)

            checkout = client.Worktree(Path.cwd(), "0" * 40, "")
            submit = client.submit_job
            with (patch.object(client, "located", return_value=checkout),
                  patch.object(client, "published_base", return_value=None),
                  patch.object(client, "prepared", side_effect=prepared),
                  patch.object(client, "conclude", side_effect=lambda _, steps, **kw: steps()),
                  patch.object(client, "report"), patch.object(client, "fetch_outputs"),
                  redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO())):
                if fail_build_on:
                    with self.assertRaises(SystemExit) as failed:
                        run_prove_checks(targets, 3)
                    self.assertEqual(failed.exception.code, 1)
                else:
                    run_prove_checks(targets, 3)
            self.assertIs(client.submit_job, submit)
            self.assertEqual(http.event_hooks["request"], [])
            session.storage.close()
        return posts

    def test_success_checks_in_the_built_session(self):
        self.assertEqual(self.handoff(), [(FIRST, "jobs"), (FIRST, "runs")])

    def test_email_only_build_provisions_hdd_without_expanding_check_scope(self):
        self.assertEqual(self.handoff(targets=["+Silmaril.Formats.Email.Eml.Audits"]),
                         [(FIRST, "jobs"), (FIRST, "runs")])

    def test_hdd_success_cannot_mask_a_make_check_failure(self):
        command = 'make() { return 23; }; lake() { echo "unexpected HDD run"; };\n'
        ran = subprocess.run(["bash", "-c", command + driver["PROVE_CHECK_COMMAND"], "check", "2", *ROOTS],
                             capture_output=True, text=True)
        self.assertEqual(ran.returncode, 23)
        self.assertEqual(ran.stdout, "")

    def test_strict_build_failure_stops_before_checks(self):
        self.assertEqual(self.handoff(fail_build_on=FIRST), [(FIRST, "jobs")])

    def test_replacement_builds_before_it_receives_checks(self):
        self.assertEqual(self.handoff(lose_session=True),
                         [(FIRST, "jobs"), (FIRST, "runs"), (SECOND, "jobs"), (SECOND, "runs")])

    def test_replacement_build_failure_stops_before_checks(self):
        self.assertEqual(self.handoff(lose_session=True, fail_build_on=SECOND),
                         [(FIRST, "jobs"), (FIRST, "runs"), (SECOND, "jobs")])


if __name__ == "__main__":
    unittest.main()
