import importlib.util
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_wait_for_job", HERE / "ci-wait-for-job.py")
wait = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wait)

JOB = "lean / check on prove"


def run(status="in_progress", conclusion=None, attempt=1, number=1):
    return {"id": number, "run_attempt": attempt, "status": status, "conclusion": conclusion}


def job(status, conclusion=None, name=JOB):
    return {"name": name, "status": status, "conclusion": conclusion}


class DecideTests(unittest.TestCase):
    def decide(self, runs, jobs, elapsed=0, timeout=1200):
        return wait.decide(runs, jobs, JOB, elapsed, timeout, 120)[0]

    def test_waits_for_a_run_to_appear_then_gives_up(self):
        self.assertEqual(self.decide([], [], elapsed=30), "wait")
        self.assertEqual(self.decide([], [], elapsed=120), "go")

    def test_waits_while_the_job_has_not_started(self):
        self.assertEqual(self.decide([run()], []), "wait")
        self.assertEqual(self.decide([run()], [job("queued")]), "wait")
        self.assertEqual(self.decide([run("queued")], []), "wait")
        self.assertEqual(self.decide([run("pending")], [job("waiting")]), "wait")

    def test_goes_once_the_job_runs_or_ran(self):
        self.assertEqual(self.decide([run()], [job("in_progress")]), "go")
        self.assertEqual(self.decide([run()], [job("completed", "success")]), "go")
        self.assertEqual(self.decide([run()], [job("completed", "failure")]), "go")

    def test_goes_when_the_job_is_skipped_or_the_run_is_over(self):
        self.assertEqual(self.decide([run()], [job("completed", "skipped")]), "go")
        self.assertEqual(self.decide([run("completed", "cancelled")], []), "go")
        self.assertEqual(self.decide([run("completed", "success")], [job("queued")]), "go")

    def test_other_jobs_do_not_count(self):
        self.assertEqual(self.decide([run()], [job("completed", "success", name="changes")]), "wait")

    def test_reads_the_newest_attempt(self):
        runs = [run("completed", "failure", attempt=1), run("queued", attempt=2)]
        self.assertEqual(self.decide(runs, [job("queued")]), "wait")

    def test_never_waits_past_the_timeout(self):
        self.assertEqual(self.decide([run("queued")], [], elapsed=1200), "go")


if __name__ == "__main__":
    unittest.main()
