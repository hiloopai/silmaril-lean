"""Exercise the Explorer's import-group scheduler without loading Lean."""
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import threading
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / 'tools/compiler-explorer/cexplorer.py'


class ExportBatches(unittest.TestCase):
    def setUp(self):
        self.main = runpy.run_path(str(DRIVER))['main']
        self.out = io.BytesIO()
        self.err = io.BytesIO()
        self.enterContext(patch.object(sys, 'stdout', buffer=self.out))
        self.enterContext(patch.object(sys, 'stderr', buffer=self.err))

    def launch(self, batches, width):
        with patch.dict(os.environ, CHECK_JOBS=width), patch.object(
            sys, 'stdin', buffer=io.BytesIO(json.dumps(batches).encode())
        ):
            return self.main([str(DRIVER), '--export-batches', '300'])

    def test_wide_order_and_failure(self):
        # Hold the first group until the second worker has run both others.
        paired = threading.Barrier(2, timeout=10)
        last = threading.Event()
        seen = []

        def export(command, *, cwd, timeout, capture_output):
            self.assertEqual(command[:2], [str(ROOT / '.lake/build/bin/cexplorer-export'), '--batch'])
            self.assertEqual(cwd, ROOT)
            self.assertTrue(capture_output)
            self.assertEqual(timeout, 280)
            group, = command[2:]
            seen.append((group, threading.get_ident()))
            if group == 'a':
                paired.wait()
                self.assertTrue(last.wait(10))
            elif group == 'b':
                paired.wait()
            else:
                last.set()
            return subprocess.CompletedProcess(command, {'a': 7, 'b': 9, 'c': 0}[group],
                                               group.encode(), group.upper().encode())

        with patch('time.monotonic', return_value=20), patch('subprocess.run', export):
            self.assertEqual(self.launch([['a'], ['b'], ['c']], '8'), 7)
        self.assertCountEqual([name for name, _ in seen], 'abc')
        self.assertEqual(len({worker for _, worker in seen}), 2)
        self.assertEqual(self.out.getvalue(), b'abc')
        self.assertEqual(self.err.getvalue(), b'ABC')

    def test_queued_batch_does_not_get_a_fresh_deadline(self):
        paired = threading.Barrier(2, timeout=10)
        expired = threading.Event()
        finished = []

        def export(command, *, cwd, timeout, capture_output):
            self.assertEqual(timeout, 1)
            paired.wait()
            expired.set()
            finished.append(command[-1])
            return subprocess.CompletedProcess(command, 0, b'', b'')

        with patch('time.monotonic', lambda: 300 if expired.is_set() else 299), patch('subprocess.run', export):
            with self.assertRaises(subprocess.TimeoutExpired):
                self.launch([['a'], ['b'], ['c']], '8')
        self.assertCountEqual(finished, ['a', 'b'])

    def test_narrow_and_single_batch_stay_serial(self):
        for width, groups in [('7', 'abc'), ('8', 'a')]:
            with self.subTest(width=width), patch('time.monotonic', return_value=25), patch(
                'subprocess.run', return_value=subprocess.CompletedProcess([], 0)
            ) as run, patch.dict(self.main.__globals__, ThreadPoolExecutor=None):
                self.assertEqual(self.launch([[g] for g in groups], width), 0)
                self.assertEqual([call.args[0][-1] for call in run.call_args_list], list(groups))
                for call in run.call_args_list:
                    self.assertEqual(call.kwargs, {'cwd': ROOT, 'timeout': 275})


if __name__ == '__main__':
    unittest.main()
