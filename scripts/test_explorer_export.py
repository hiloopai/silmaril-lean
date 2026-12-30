"""Exercise Compiler Explorer exports without loading Lean."""
from contextlib import closing
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / 'tools/compiler-explorer/cexplorer.py'


class ProjectEvidence(unittest.TestCase):
    def test_streams_entire_project_digest(self):
        cx = runpy.run_path(str(DRIVER))
        db = self.enterContext(closing(cx['connect'](':memory:')))
        cx['ingest_manifest'](db, ROOT / 'examples/compiler-explorer/manifests/compiles-to--straight--O0--add3.json')
        project = Path(self.enterContext(TemporaryDirectory())) / 'project.sqlite'
        with closing(sqlite3.connect(project)) as source:
            source.executescript("""
                CREATE TABLE meta(key, value);
                INSERT INTO meta VALUES ('schema', 'silmaril.project-db.v0.1');
                CREATE TABLE problems(name);
                CREATE TABLE corpus(data);
                INSERT INTO corpus VALUES (zeroblob(524288));
            """)
        expected = hashlib.sha256(project.read_bytes()).hexdigest()
        with patch.object(Path, 'read_bytes', side_effect=AssertionError('whole-file read')):
            count = cx['ingest_project'](db, project)
        self.assertGreater(count, 0)
        rows = db.execute('SELECT evidence_sha256, git_commit FROM evidence')
        self.assertEqual([tuple(row) for row in rows], [(expected, 'project database ' + expected[:12])] * count)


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
