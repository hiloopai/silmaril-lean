"""Exercise archive staging and cleanup without rebuilding the page generators."""

import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import unittest


class PagesArchiveTest(unittest.TestCase):
    def test_archive_on_a_reused_worker(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = Path(__file__).resolve().parents[4]
            for name in ("Makefile", "scripts", "examples", "tools"):
                (root / name).symlink_to(repo / name)

            for name in ("lake", ".lake/build/bin/wasm-pages", "target/release/silmaril-project"):
                tool = root / name
                tool.parent.mkdir(parents=True, exist_ok=True)
                tool.symlink_to(shutil.which("true"))

            site = root / "_site"
            sentinel = site / "explore-assets" / "keep"
            sentinel.parent.mkdir(parents=True)
            sentinel.write_text("unmarked")
            archive = root / "pages-site.tar.gz"
            env = {"PATH": tmp + os.pathsep + os.environ["PATH"]}
            cmd = ["make", "pages-archive", "CARGO=true", "PYTHON=true", "CARGO_TARGET_DIR=target"]
            result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            with tarfile.open(archive) as tar:
                self.assertTrue(tar.getmember("_site/.silmaril-project-bin").mode & 0o111)
                self.assertIn("_site/acceptor-runs.json", tar.getnames())
                self.assertNotIn("_site/explore-assets/keep", tar.getnames())
            self.assertEqual(list(root.glob(".pages.*")), [])

            # A failed parallel renderer must stop indexing and publication.
            previous = archive.read_bytes()
            renderer = root / ".lake/build/bin/wasm-pages"
            renderer.unlink()
            renderer.symlink_to(shutil.which("false"))
            result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn(b"silmaril-project explore", result.stdout)
            self.assertEqual(archive.read_bytes(), previous)
            self.assertEqual(list(root.glob(".pages.*")), [])
            renderer.unlink()
            renderer.symlink_to(shutil.which("true"))

            # Simulate tar failing partway through writing the compressed archive.
            tar_cmd = root / "tar"
            tar_cmd.write_text('#!/bin/sh\necho partial > "$2"\nexit 1\n')
            tar_cmd.chmod(0o755)
            result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(archive.read_bytes(), previous)
            self.assertEqual(list(root.glob(".pages.*")), [])
            self.assertEqual(sentinel.read_text(), "unmarked")
            self.assertEqual(set(site.rglob("*")), {sentinel.parent, sentinel})
