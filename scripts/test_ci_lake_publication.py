import importlib.util
from datetime import datetime, timedelta, timezone
from pathlib import Path
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_lake_publication", HERE / "ci-lake-publication.py")
pub = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pub)

NOW = datetime(2026, 12, 5, 3, 0, tzinfo=timezone.utc)
# Main's history, oldest first.
O, A, B, C = ("0" * 40), ("a" * 40), ("b" * 40), ("c" * 40)
ORDER = {O: 0, A: 1, B: 2, C: 3}
CALLS = []


def relation(base, other):
    """GitHub's compare status of `other` against `base` on the linear history above."""
    CALLS.append((base, other))
    if ORDER[other] == ORDER[base]:
        return "identical"
    return "ahead" if ORDER[other] > ORDER[base] else "behind"


def job(step=None, name="publish / Publish main's Lake build"):
    """A publish job as the jobs API lists it; `step` is the publish step's conclusion, or None
    when the job never reached it (the guard said no, or it was cancelled or queued)."""
    steps = [] if step is None else [{"name": pub.STEP, "conclusion": step}]
    return {"name": name, "conclusion": step, "steps": steps}


PUBLISHED, GUARD_ONLY, FAILED, CANCELLED = [job("success")], [job()], [job("failure")], [job("cancelled")]


def run(commit, minutes_ago=5, status="completed", jobs=PUBLISHED, *, attempt=1):
    at = NOW - timedelta(minutes=minutes_ago)
    return pub.Run(commit, status, at, at, lambda: pub.published(jobs), attempt)


class DispatchTests(unittest.TestCase):
    def dispatch(self, commit, head, runs):
        return pub.dispatch(commit, head, list(runs), NOW, relation)[0]

    def test_head_with_nothing_published_dispatches(self):
        self.assertEqual(self.dispatch(A, A, []), "dispatch")

    def test_published_or_running_publication_of_the_commit_covers_it(self):
        self.assertEqual(self.dispatch(A, A, [run(A)]), "skip")
        self.assertEqual(self.dispatch(A, A, [run(A, status="queued", jobs=[])]), "skip")

    def test_a_run_that_did_not_publish_does_not_cover_it(self):
        for jobs in (GUARD_ONLY, FAILED, CANCELLED):
            with self.subTest(jobs=jobs):
                self.assertEqual(self.dispatch(A, A, [run(A, jobs=jobs)]), "dispatch")

    def test_never_names_a_newer_unchecked_head(self):
        action, reason = pub.dispatch(A, C, [], NOW, relation)
        self.assertEqual(action, "dispatch")
        self.assertIn(f"publishing this run's {A}", reason)

    def test_a_newer_publication_covers_it(self):
        self.assertEqual(self.dispatch(A, C, [run(B, minutes_ago=120)]), "skip")

    def test_moved_on_throttle(self):
        self.assertEqual(self.dispatch(B, C, [run(A, status="in_progress", jobs=[])]), "skip")
        self.assertEqual(self.dispatch(B, C, [run(A, minutes_ago=29)]), "skip")
        self.assertEqual(self.dispatch(B, C, [run(A, minutes_ago=31)]), "dispatch")

    def test_failures_do_not_restart_the_window(self):
        runs = [run(A, minutes_ago=1, jobs=FAILED), run(O, minutes_ago=40)]
        self.assertEqual(self.dispatch(B, C, runs), "dispatch")


class GuardTests(unittest.TestCase):
    def guard(self, commit, attempts=(), runs=()):
        return pub.guard(commit, list(attempts), list(runs), relation)[0]

    def test_publishes_with_nothing_newer(self):
        self.assertEqual(self.guard(B, runs=[run(A), run(O, minutes_ago=50)]), "publish")

    def test_earlier_attempts(self):
        self.assertEqual(self.guard(B, attempts=[PUBLISHED]), "skip")
        for jobs in (GUARD_ONLY, FAILED, CANCELLED, []):
            with self.subTest(jobs=jobs):
                self.assertEqual(self.guard(B, attempts=[jobs]), "publish")

    def test_only_a_publish_step_that_succeeded_covers_the_commit(self):
        self.assertEqual(self.guard(B, runs=[run(B)]), "skip")
        self.assertEqual(self.guard(B, runs=[run(B, jobs=GUARD_ONLY), run(A, minutes_ago=50)]),
                         "publish")

    def test_retry_after_the_successor_was_cancelled_or_replaced(self):
        # A's first attempt deferred to newer B, which then never wrote a seed.
        for successor in (GUARD_ONLY, FAILED, CANCELLED):
            with self.subTest(successor=successor):
                self.assertEqual(self.guard(A, attempts=[GUARD_ONLY],
                                            runs=[run(B, minutes_ago=1, jobs=successor),
                                                  run(O, minutes_ago=50)]), "publish")

    def test_never_publishes_an_older_commit_after_a_newer_one(self):
        self.assertEqual(self.guard(B, runs=[run(C)]), "skip")

    def test_newer_receipts_can_be_older_by_creation_time(self):
        self.assertEqual(self.guard(B, runs=[run(O, minutes_ago=5), run(C, minutes_ago=50)]),
                         "skip")

    def test_queued_retry_does_not_hide_a_newer_receipt(self):
        self.assertEqual(self.guard(B, runs=[run(C, status="queued", attempt=2)]), "skip")

    def test_runs_that_did_not_publish_are_never_compared(self):
        # A failed manual run titled with a mistyped commit GitHub can't compare.
        typo = "f" * 40
        self.assertEqual(self.guard(B, runs=[run(typo, minutes_ago=1, jobs=FAILED), run(A)]),
                         "publish")
        self.assertEqual(pub.dispatch(B, B, [run(typo, jobs=FAILED)], NOW, relation)[0],
                         "dispatch")

    def test_out_of_order_lookups_still_use_the_newest_matching_run(self):
        older_ready = Event()

        def compare(base, other):
            if other == C:
                self.assertTrue(older_ready.wait(timeout=5))
            else:
                older_ready.set()
            return relation(base, other)

        runs = [run(B, minutes_ago=10), run(C, minutes_ago=1)]
        action, reason = pub.guard(A, [], runs, compare)
        self.assertEqual(action, "skip")
        self.assertIn(C, reason)

    def test_later_match_cannot_hide_an_api_error(self):
        def compare(base, other):
            if other == B:
                raise RuntimeError("compare failed")
            return relation(base, other)

        with self.assertRaisesRegex(RuntimeError, "compare failed"):
            pub.guard(A, [], [run(B), run(A)], compare)

    def test_guard_checks_the_last_partial_batch_and_stops_after_a_match(self):
        older = run(C, minutes_ago=60)
        runs = [run(O) for _ in range(48)] + [older]
        self.assertEqual(self.guard(A, runs=runs), "skip")
        # A fresh search with a match up front must not request all 50 receipts.
        with patch.object(pub, "published", wraps=pub.published) as receipts:
            self.assertEqual(self.guard(A, runs=[run(A)] + [run(O) for _ in range(49)]), "skip")
            self.assertLessEqual(receipts.call_count, 4)

    def test_guard_is_recomputed_after_newer_publication(self):
        self.assertEqual(self.guard(B, attempts=[FAILED], runs=[run(A)]), "publish")
        self.assertEqual(self.guard(B, attempts=[FAILED], runs=[run(A), run(C)]), "skip")


class BaseTests(unittest.TestCase):
    def base(self, before, runs, checked_commits):
        return pub.base_for(before, list(runs), relation, lambda c: c in checked_commits)

    def test_a_docs_only_push_that_replaced_a_lean_push(self):
        # B (Lean) was replaced by docs-only C before B's CI ran; A was checked and published.
        self.assertEqual(self.base(B, [run(A)], {A}), (A, False))

    def test_a_manual_publication_of_an_unchecked_commit_does_not_count(self):
        # B was published by hand but its CI never checked it: compare with checked A.
        self.assertEqual(self.base(B, [run(B, minutes_ago=1), run(A, minutes_ago=30)], {A}),
                         (A, False))

    def test_runs_that_did_not_publish_do_not_count(self):
        self.assertEqual(self.base(C, [run(B, jobs=GUARD_ONLY), run(O, minutes_ago=50)], {B, O}),
                         (O, False))

    def test_previous_tip_checked_and_published(self):
        self.assertEqual(self.base(B, [run(B)], {B}), (B, False))

    def test_none_in_view_selects_lean(self):
        self.assertEqual(self.base(B, [run(B)], set()), (B, True))
        self.assertEqual(self.base("x", [], set()), ("x", True))

    def test_ignores_checked_publication_ahead_of_the_previous_tip(self):
        self.assertEqual(self.base(B, [run(C), run(A, minutes_ago=50)], {A, C}), (A, False))
        self.assertEqual(self.base(B, [run(C)], {C}), (B, True))


class BaseFallbackTests(unittest.TestCase):
    def test_an_api_failure_compares_with_the_previous_tip_and_selects_lean(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        out = Path(folder.name) / "output"
        argv = ["ci-lake-publication.py", "--repo", "org/repo", "--base-for", B, "--output", str(out)]
        with patch.object(pub, "lake_runs", side_effect=RuntimeError("HTTP 502")), \
                patch.object(pub.sys, "argv", argv), patch("builtins.print"):
            self.assertEqual(pub.main(), 0)
        self.assertEqual(out.read_text(), f"base={B}\nforce=true\n")


class SourceTests(unittest.TestCase):
    def test_trial_requires_a_successful_push_including_latest_time_budget(self):
        source = dict(path=".github/workflows/ci.yml", event="push", head_branch="main",
                      head_sha=B, status="completed", conclusion="success")
        jobs = [dict(name=name, conclusion="success")
                for name in ("CI", pub.LEAN, "CI time budget / budget")]
        def verify():
            return pub.verified_source("org/repo", B, "12", trial=True)
        with patch.object(pub, "gh", return_value=source), patch.object(
                pub, "jobs_for", return_value=jobs) as fetch:
            self.assertTrue(verify())
            fetch.assert_called_once_with("org/repo", "12", latest=True)
            with patch.dict(source, conclusion="failure"):
                self.assertFalse(verify())
            with patch.dict(jobs[-1], conclusion="skipped"):
                self.assertFalse(verify())
            jobs.append(jobs[0])
            self.assertFalse(verify())

    def test_trial_history_stays_out_of_the_production_base(self):
        with patch.object(pub, "gh", return_value={"workflow_runs": [], "total_count": 0}) as fetch:
            pub.lake_runs("org/repo")
            self.assertIn("/workflows/lake-publish.yml/", fetch.call_args.args[0])
            pub.lake_runs("org/repo", trial=True)
            self.assertIn("/workflows/lake-trial.yml/", fetch.call_args.args[0])


    def test_source_must_check_the_exact_sha_on_main_push(self):
        source = {"path": ".github/workflows/ci.yml", "event": "push", "head_branch": "main",
                  "head_sha": B}
        result = {"name": "CI", "conclusion": "success"}
        lean = {"name": pub.LEAN, "conclusion": "success"}
        with patch.object(pub, "gh", return_value=source), patch.object(
                pub, "jobs_for", return_value=[result, lean]):
            self.assertTrue(pub.verified_source("org/repo", B, "12"))
            self.assertFalse(pub.verified_source("org/repo", C, "12"))
            self.assertFalse(pub.verified_source("org/repo", B, ""))
            with patch.dict(source, {"event": "pull_request"}):
                self.assertFalse(pub.verified_source("org/repo", B, "12"))
        with patch.object(pub, "gh", return_value=source), patch.object(
                pub, "jobs_for", return_value=[lean]):
            self.assertFalse(pub.verified_source("org/repo", B, "12"))


class WorkflowTests(unittest.TestCase):
    def test_trial_keeps_both_locks_and_the_guard_before_any_publish(self):
        trial = (HERE.parent / ".github/workflows/lake-trial.yml").read_text()
        self.assertIn("group: lake-publish\n  cancel-in-progress: false", trial)
        self.assertIn("group: main-lake-worker\n      cancel-in-progress: false", trial)
        self.assertIn("run-name: Lake pool ${{ inputs.commit }}", trial)
        self.assertLess(trial.index(f"name: {pub.JOB}"), trial.index("--trial"))
        self.assertLess(trial.index("--trial"), trial.index(f"name: {pub.STEP}"))
        self.assertIn(f"name: {pub.STEP}\n        if: steps.guard.outputs.publish == 'true'", trial)


    def test_main_checks_and_publication_share_one_non_cancelling_job_group(self):
        workflows = HERE.parent / ".github" / "workflows"
        ci = (workflows / "ci.yml").read_text()
        publisher = (workflows / "lake-publish.yml").read_text()
        # Separate outer groups coalesce pushes and publications independently.
        # Only one job from each can reach the inner group at a time.
        self.assertIn("  group: ci-${{ github.ref }}\n", ci.split("\njobs:")[0])
        self.assertIn("  group: lake-publish\n", publisher.split("\njobs:")[0])
        changes = ci.split("\n  changes:\n")[1].split("\n  helpers:")[0]
        self.assertIn("    concurrency: &main-lake\n"
                      "      group: ${{ github.event_name == 'push' && github.ref == 'refs/heads/main' && "
                      "'main-lake-worker' || format('ci-lake-{0}', github.run_id) }}\n"
                      "      cancel-in-progress: false\n", changes)
        lean = ci.split("\n  lean:\n")[1].split("\n  probes:")[0]
        self.assertIn("    needs: changes\n", lean)
        self.assertIn("    concurrency: *main-lake\n", lean)
        self.assertIn("    concurrency:\n      group: main-lake-worker\n"
                      "      cancel-in-progress: false\n", publisher.split("\n  publish:\n")[1])

    def test_the_publish_step_keeps_the_names_the_guard_reads(self):
        workflow = (HERE.parent / ".github" / "workflows" / "lake-publish.yml").read_text()
        self.assertIn(f"      - name: {pub.STEP}\n", workflow)
        self.assertIn(f"    name: {pub.JOB}\n", workflow)

    def test_guard_runs_inside_publish_before_the_credential_step(self):
        workflow = (HERE.parent / ".github" / "workflows" / "lake-publish.yml").read_text()
        self.assertNotIn("needs: guard", workflow)
        self.assertNotIn("\n  guard:", workflow)
        self.assertLess(workflow.index(f"name: {pub.JOB}"), workflow.index("id: guard"))
        self.assertLess(workflow.index("id: guard"), workflow.index("name: Assume the Lean CAS role"))
        publish_step = workflow.split(f"      - name: {pub.STEP}\n", 1)[1]
        self.assertTrue(publish_step.startswith("        if: steps.guard.outputs.publish == 'true'"))

    def test_ci_keeps_the_lean_job_name_the_base_reads(self):
        self.assertIn("    name: check on prove\n",
                      (HERE.parent / ".github" / "workflows" / "ci-lean.yml").read_text())


if __name__ == "__main__":
    unittest.main()
