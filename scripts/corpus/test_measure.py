"""Exercise exit propagation and non-clobbering stage receipts."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class StageReceipts(unittest.TestCase):
    def test_receipts_and_failures(self):
        with tempfile.TemporaryDirectory() as d:
            repo = Path(d) / 'repo'
            repo.mkdir()

            def git(*args):
                return subprocess.check_output(['git', *args], cwd=repo)

            git('init', '-q')
            pin = repo / 'lean-toolchain'
            pin.write_bytes((Path(__file__).resolve().parents[2] / pin.name).read_bytes())
            git('add', pin.name)
            git('-c', 'user.name=Test', '-c', 'user.email=test@example.org',
                '-c', 'commit.gpgsign=false', 'commit', '-qm', 'fixture')
            head = git('rev-parse', 'HEAD').decode().strip()

            def measure(status):
                r = subprocess.run([sys.executable, str(Path(__file__).with_name('measure.py').resolve()),
                                    '--stage', 'test', '--output', d, '--target', 'host', '--',
                                    sys.executable, '-c', f'raise SystemExit({status})'], cwd=repo, capture_output=True)
                self.assertEqual(r.returncode, status, r.stderr)

            measure(0)
            untracked = repo / 'extra.txt'
            untracked.touch()
            measure(1)
            untracked.unlink()
            pin.write_text('modified\n')
            measure(7)

            receipts = [json.loads(p.read_text()) for p in Path(d).glob('*.json')]
            self.assertEqual(len({r['run_id'] for r in receipts}), 3)
            self.assertTrue(all(r['wall_seconds'] > 0 for r in receipts))
            self.assertTrue(all(r['peak_rss_kib'] > 0 for r in receipts))
            self.assertEqual({r['repository']['commit'] for r in receipts}, {head})
            empty = hashlib.sha256(b'').hexdigest()
            modified = hashlib.sha256(git('diff', 'HEAD')).hexdigest()
            self.assertNotEqual(empty, modified)
            self.assertCountEqual(
                [(r['exit_code'], r['repository']['dirty'], r['repository']['diff_sha256']) for r in receipts],
                [(0, False, empty), (1, True, empty), (7, True, modified)])


if __name__ == '__main__':
    unittest.main()
