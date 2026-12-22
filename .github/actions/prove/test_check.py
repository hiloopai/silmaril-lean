"""Offline contract checks against the installed client."""

import hashlib
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import httpx
from covalence import Cid, Value
from covalence.checker import CheckResult, CheckRun, Verdict
from hiloop_common.prove.records import State, status_of
from hiloop_common.prove.release import Manifest

import check as client


def receipt(verdict, **artifacts):
    result = CheckResult(Value("request").cid(), verdict)
    run = CheckRun(
        Value(result.model_dump()).cid(),
        int(verdict != Verdict.PASS),
        1,
        artifacts=artifacts,
    )
    return State(
        request=result.request,
        head=2,
        status=status_of(verdict),
        run_cid=Value(run.model_dump()).cid(),
        run=run,
        result=result,
    )


class CheckTests(unittest.TestCase):
    def setUp(self):
        self.env = dict(
            GITHUB_REPOSITORY="hiloopai/silmaril-lean",
            GITHUB_REPOSITORY_ID="1433435622",
            GITHUB_REF="refs/heads/main",
            GITHUB_SHA="a" * 40,
            GITHUB_RUN_ID="81",
            GITHUB_RUN_ATTEMPT="2",
            COMMIT="a" * 40,
            OPERATION="suite",
            CHECKED_RUN="79",
            WAX="false",
        )
        self.release = SimpleNamespace(
            checker_cid=Value("checker").cid(),
            image="sha256:" + hashlib.sha256(b"image").hexdigest(),
            checker=SimpleNamespace(output_bytes=128),
        )
        self.out = Path(self.enterContext(tempfile.TemporaryDirectory())) / "results"

    def work(self, name, event=None, **override):
        return client.project(
            dict(self.env, GITHUB_EVENT_NAME=name, **override), event, None
        )

    def collect(self, *args):
        return client.collect(*args, environment=client.Env.STAGING)

    def test_targets(self):
        self.assertEqual(
            client.target(client.Env.STAGING).space, "prove-staging-1433435622"
        )
        self.assertEqual(
            client.target(client.Env.PRODUCTION).space, "prove-production-1433435622"
        )
        self.assertTrue(self.work("push", WAX="true").wax)
        with self.assertRaises(ValueError):
            self.work("push", WAX="true", OPERATION="pages")

    def test_budget_uses_the_verified_plan(self):
        output = self.out.parent / "github-output"
        with patch.dict(client.os.environ, {"GITHUB_OUTPUT": str(output)}):
            for full in (True, False):
                client.selected(SimpleNamespace(full=full))
        self.assertEqual(
            output.read_text().splitlines(), ["full-suite=true", "full-suite=false"]
        )

    def test_fresh_lanes(self):
        for name, lane in (
            ("push", "main"),
            ("workflow_dispatch", "dispatch"),
            ("schedule", "nightly"),
        ):
            work = self.work(name)
            self.assertEqual((work.lane, work.fresh), (lane, "81-2"))
        self.assertTrue(self.work("workflow_dispatch", OPERATION="pages").pages)
        for override in (
            dict(COMMIT="b" * 40),
            dict(GITHUB_REF="refs/heads/topic"),
            dict(OPERATION="record"),
        ):
            with self.assertRaises(ValueError):
                self.work("push", **override)

    def test_merge_requires_both_parents_and_same_repository(self):
        base, head = "b" * 40, "c" * 40
        pr = dict(
            number=7,
            base=dict(sha=base, ref="main"),
            head=dict(sha=head, repo=dict(id=int(client.REPO_ID))),
        )

        def check():
            return self.work(
                "pull_request", dict(pull_request=pr), GITHUB_REF="refs/pull/7/merge"
            )

        raw = f"tree {'d' * 40}\nparent {base}\nparent {head}\n\n".encode()
        with patch.object(client, "git_commit", return_value=raw):
            self.assertTrue(check().against_main)
            for subject, key, value in (
                (pr["base"], "sha", head),
                (pr["head"], "sha", base),
                (pr["head"]["repo"], "id", 1),
            ):
                with patch.dict(subject, {key: value}), self.assertRaises(ValueError):
                    check()

    def test_failed_build_keeps_wasm_for_this_run(self):
        data = b'{"success":false}'
        state = receipt(Verdict.FAIL, **{"wasm-checks.json": Cid.of(data)})

        def respond(request):
            self.assertEqual(request.url.params["run_cid"], str(state.run_cid))
            self.assertEqual(request.url.path, f"/ci/checks/{state.request}/blocks")
            return httpx.Response(200, content=data)

        with httpx.Client(
            base_url="https://example.org/ci/", transport=httpx.MockTransport(respond)
        ) as http:
            self.assertEqual(
                self.collect(
                    http, self.release, self.work("push"), state, "", self.out
                ),
                1,
            )
        self.assertEqual((self.out / "wasm-checks.json").read_bytes(), data)

    def test_pages_requires_the_archive_and_never_unpacks_it(self):
        work = self.work("push", OPERATION="pages")
        data = b"archive payload"
        state = receipt(Verdict.PASS, **{"pages-site.tar.gz": Cid.of(data)})
        transport = httpx.MockTransport(lambda _: httpx.Response(200, content=data))
        with httpx.Client(
            base_url="https://example.org/ci/", transport=transport
        ) as http:
            self.assertEqual(
                self.collect(http, self.release, work, state, "", self.out), 0
            )
        self.assertEqual((self.out / "pages-site.tar.gz").read_bytes(), data)
        with self.assertRaises(KeyError):
            self.collect(
                None, self.release, work, receipt(Verdict.PASS), "", self.out / "next"
            )

    def test_production_pages_returns_verified_bytes_to_the_site_gate(self):
        work = self.work("push", OPERATION="pages")
        data = b"archive payload"
        state = receipt(Verdict.PASS, **{"pages-site.tar.gz": Cid.of(data)})
        transport = httpx.MockTransport(lambda _: httpx.Response(200, content=data))
        with httpx.Client(
            base_url="https://example.org/ci/", transport=transport
        ) as http:
            self.assertEqual(
                client.collect(
                    http, self.release, work, state, "", self.out, client.Env.PRODUCTION
                ),
                0,
            )
        self.assertEqual((self.out.parent / "pages-site.tar.gz").read_bytes(), data)
        self.assertFalse((self.out / "pages-site.tar.gz").exists())

    def test_no_promotion_on_failure_or_missing_record(self):
        work = self.work("workflow_dispatch", OPERATION="record")
        self.assertEqual(
            self.collect(
                None, self.release, work, receipt(Verdict.FAIL), "79", self.out
            ),
            1,
        )
        with self.assertRaises(KeyError):
            self.collect(
                None, self.release, work, receipt(Verdict.PASS), "79", self.out / "next"
            )

    def test_promotion_and_readback_bind_the_checked_push(self):
        work = self.work("workflow_dispatch", OPERATION="record", COMMIT="b" * 40)
        record = Value("record").cid()
        state = receipt(Verdict.PASS, **{"lake-record.tar": record})
        manifest = Manifest(
            head=work.head,
            checked_run="79",
            request=state.request,
            run=state.run_cid,
            space=client.target(client.Env.STAGING).space,
            repository=work.repository,
            ref="build",
            readers=dict(public=True),
            checker=self.release.checker_cid,
            image=self.release.image,
            artifact="lake-record.tar",
            record=record,
            publisher_run="81",
            publisher_attempt="2",
            previous=None,
        )
        calls = []

        def respond(request):
            calls.append(request.method)
            self.assertEqual(request.url.path, "/ci/checks/refs/build")
            return httpx.Response(200, content=manifest.model_dump_json())

        with httpx.Client(
            base_url="https://example.org/ci/", transport=httpx.MockTransport(respond)
        ) as http:
            self.assertEqual(
                self.collect(http, self.release, work, state, "79", self.out), 0
            )
        self.assertEqual(calls, ["POST", "GET"])
        self.assertEqual(
            (self.out / "build.json").read_text(), manifest.model_dump_json()
        )

        with (
            httpx.Client(
                base_url="https://example.org/ci/",
                transport=httpx.MockTransport(respond),
            ) as http,
            self.assertRaisesRegex(ValueError, "approved public build"),
        ):
            client.collect(
                http,
                self.release,
                work,
                state,
                "79",
                self.out / "wrong",
                client.Env.PRODUCTION,
            )
