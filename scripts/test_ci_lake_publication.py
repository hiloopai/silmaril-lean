import importlib.util
from datetime import datetime, timedelta, timezone
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_lake_publication", HERE / "ci-lake-publication.py")
pub = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pub)

NOW = datetime(2026, 12, 5, 3, 0, tzinfo=timezone.utc)
A, B, C = ("a" * 40), ("b" * 40), ("c" * 40)


def run(commit, status="completed", conclusion="success", minutes_ago=5, titled=True, number=1):
    at = (NOW - timedelta(minutes=minutes_ago)).isoformat().replace("+00:00", "Z")
    return {"databaseId": number, "displayTitle": f"Lake pool {commit}" if titled else "a commit message",
            "headSha": commit if not titled else C, "status": status,
            "conclusion": conclusion if status == "completed" else "",
            "createdAt": at, "updatedAt": at}


class DecideTests(unittest.TestCase):
    def decide(self, commit, head, runs):
        return pub.decide(commit, head, runs, NOW)[0]

    def test_head_with_no_runs_publishes(self):
        self.assertEqual(self.decide(A, A, []), "dispatch")

    def test_success_or_unfinished_run_of_the_commit_covers_it(self):
        self.assertEqual(self.decide(A, A, [run(A)]), "skip")
        self.assertEqual(self.decide(A, A, [run(A, status="in_progress")]), "skip")
        self.assertEqual(self.decide(A, A, [run(A, status="queued")]), "skip")
        self.assertEqual(self.decide(A, A, [run(A, status="pending")]), "skip")

    def test_failed_cancelled_or_skipped_run_does_not_suppress_a_retry(self):
        for conclusion in ("failure", "cancelled", "skipped", "timed_out"):
            with self.subTest(conclusion=conclusion):
                self.assertEqual(self.decide(A, A, [run(A, conclusion=conclusion)]), "dispatch")

    def test_failure_after_an_older_success_still_retries(self):
        runs = [run(A, conclusion="failure", minutes_ago=1, number=2), run(B, minutes_ago=50)]
        self.assertEqual(self.decide(A, A, runs), "dispatch")

    def test_the_run_commit_comes_from_the_title_not_the_dispatching_head(self):
        # A run dispatched for A while main was at C: it publishes A, not C.
        self.assertEqual(self.decide(C, C, [run(A)]), "dispatch")
        self.assertEqual(self.decide(A, C, [run(A)]), "skip")

    def test_untitled_older_runs_publish_their_head(self):
        self.assertEqual(self.decide(A, A, [run(A, titled=False)]), "skip")

    def test_head_publishes_beside_another_commit_s_unfinished_run(self):
        # It queues behind the running one in lake-publish.yml's concurrency group.
        self.assertEqual(self.decide(A, A, [run(B, status="in_progress")]), "dispatch")

    def test_superseded_commit_waits_for_a_running_publication(self):
        self.assertEqual(self.decide(A, B, [run(C, status="in_progress", minutes_ago=90)]), "skip")

    def test_superseded_commit_within_the_window_of_a_success(self):
        self.assertEqual(self.decide(A, B, [run(C, minutes_ago=29)]), "skip")

    def test_superseded_commit_publishes_itself_after_the_window(self):
        self.assertEqual(self.decide(A, B, [run(C, minutes_ago=31)]), "dispatch")
        self.assertEqual(self.decide(A, B, []), "dispatch")

    def test_failures_do_not_restart_the_window(self):
        runs = [run(C, conclusion="failure", minutes_ago=1, number=2), run(B, minutes_ago=40)]
        self.assertEqual(self.decide(A, B, runs), "dispatch")

    def test_it_never_names_main_s_newer_head(self):
        for runs in ([], [run(C, minutes_ago=40)]):
            action, reason = pub.decide(A, B, runs, NOW)
            self.assertEqual(action, "dispatch")
            self.assertIn(f"publishing this run's {A}", reason)

    def test_rejects_malformed_commits(self):
        with self.assertRaises(ValueError):
            pub.decide("main", A, [], NOW)


if __name__ == "__main__":
    unittest.main()
