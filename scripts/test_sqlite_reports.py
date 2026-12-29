"""Exercise the report checker's scheduling without running either executable."""
import os
from pathlib import Path
import runpy
from threading import Barrier, current_thread
import unittest
from unittest.mock import patch


DRIVER = Path(__file__).resolve().parents[1] / "tests/formats/sqlite-reports/check.py"
check_cases = runpy.run_path(str(DRIVER))["check_cases"]


class ReportTests(unittest.TestCase):
    def test_narrow_or_standalone_checks_stay_serial(self):
        caller = current_thread()
        for env in ({}, {"CHECK_JOBS": "7"}):
            with self.subTest(env=env), patch.dict(os.environ, env, clear=True):
                done = []

                def check(i):
                    self.assertIs(current_thread(), caller)
                    done.append(i)
                    return i

                self.assertEqual(check_cases(range(6), check), 15)
                self.assertEqual(done, list(range(6)))

    @patch.dict(os.environ, CHECK_JOBS="16")
    def test_four_at_a_time_including_partial_last_wave(self):
        barrier = Barrier(4, timeout=5)
        done = []

        def check(i):
            start = i // 4 * 4
            self.assertCountEqual(done[:start], range(start))
            if i < 8:
                barrier.wait()
            done.append(i)
            return i

        self.assertEqual(check_cases(range(11), check), 55)
        self.assertCountEqual(done, range(11))

    @patch.dict(os.environ, CHECK_JOBS="8")
    def test_any_failed_case_drains_siblings_and_stops_later_waves(self):
        for failure in range(4):
            with self.subTest(failure=failure):
                barrier = Barrier(4, timeout=5)
                done = []

                def check(i):
                    try:
                        barrier.wait()
                        if i == failure:
                            raise AssertionError("wrong report")
                        return i
                    finally:
                        done.append(i)

                with self.assertRaisesRegex(AssertionError, "wrong report"):
                    check_cases(range(8), check)
                self.assertCountEqual(done, range(4))
