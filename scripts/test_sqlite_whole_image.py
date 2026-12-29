"""Check snapshot scheduling without the Lean binary or SQLite corpus."""
import os
from pathlib import Path
import runpy
from threading import Barrier
import unittest
from unittest.mock import patch


DRIVER = Path(__file__).resolve().parents[1] / "tests/formats/sqlite-whole-image/check.py"
check_images = runpy.run_path(str(DRIVER))["check_images"]


class WholeImageTests(unittest.TestCase):
    def test_standalone_and_narrow_checks_consume_one_case_at_a_time(self):
        for env in ({}, {"CHECK_JOBS": "7"}):
            with self.subTest(env=env), patch.dict(os.environ, env, clear=True):
                done = []

                def cases():
                    for i in range(5):
                        self.assertEqual(done, list(range(i)))
                        yield i

                def check(i):
                    done.append(i)
                    return {"images": 1}

                self.assertEqual(check_images(cases(), check)["images"], 5)

    @patch.dict(os.environ, CHECK_JOBS="16")
    def test_bounded_waves_preserve_counts_including_partial_wave(self):
        barrier = Barrier(4, timeout=5)
        done = []

        def cases():
            for i in range(10):
                if i % 4 == 0:
                    self.assertCountEqual(done, range(i))
                yield i

        def check(i):
            if i < 8:
                barrier.wait()
            done.append(i)
            return {"images": 1, "library rows": i, "stops": i % 2}

        self.assertEqual(dict(check_images(cases(), check)),
                         {"images": 10, "shell rows": 0, "library rows": 45, "stops": 5})
        self.assertCountEqual(done, range(10))

    @patch.dict(os.environ, CHECK_JOBS="8")
    def test_failure_drains_running_siblings_and_stops_before_next_snapshot(self):
        for failure in range(4):
            with self.subTest(failure=failure):
                barrier = Barrier(4, timeout=5)
                built, done = [], []

                def cases():
                    for i in range(8):
                        built.append(i)
                        yield i

                def check(i):
                    barrier.wait()
                    try:
                        if i == failure:
                            raise AssertionError("wrong row order")
                        return {"images": 1}
                    finally:
                        done.append(i)

                with self.assertRaisesRegex(AssertionError, "wrong row order"):
                    check_images(cases(), check)
                self.assertEqual(built, list(range(4)))
                self.assertCountEqual(done, built)
