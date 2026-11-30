import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_targets", HERE / "ci-targets.py")
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)

# The original scoped list that exceeded the prove client's argv limit.
PR942 = (HERE / "testdata" / "ci-targets-942.txt").read_text().split()


class ChunkTests(unittest.TestCase):
    def test_empty_and_short_lists(self):
        self.assertEqual(list(ci.chunks([])), [])
        self.assertEqual(list(ci.chunks(["+Example", "tool"])), ["+Example tool"])

    def test_exact_limit_and_split_at_target(self):
        self.assertEqual(list(ci.chunks(["abc", "de", "f"], limit=6)), ["abc de", "f"])

    def test_utf8_bytes_counted(self):
        self.assertEqual(list(ci.chunks(["é", "x"], limit=3)), ["é", "x"])
        with self.assertRaises(ValueError):
            list(ci.chunks(["éé"], limit=3))

    def test_cli_reconstructs_oversized_scope_in_bash(self):
        source = " ".join(PR942)
        self.assertGreater(len(source), ci.LIMIT)
        transported = subprocess.check_output(
            [sys.executable, str(HERE / "ci-targets.py"), source], text=True
        ).splitlines()
        self.assertGreater(len(transported), 1)
        self.assertTrue(all(len(part.encode("utf-8")) <= ci.LIMIT for part in transported))
        reconstructed = subprocess.check_output(
            ["bash", "-c", 'printf "%s" "$*"', "check", *transported], text=True
        )
        self.assertEqual(reconstructed, source)


if __name__ == "__main__":
    unittest.main()
