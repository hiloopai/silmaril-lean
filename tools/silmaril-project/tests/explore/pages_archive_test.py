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

            manifest = root / "silmaril.toml"
            manifest.write_text('modules = ["ProjectSelfTest", "Example.NewRoot"]\n')
            lake = root / "lake"
            lake.write_text(
                '#!/bin/sh\n'
                'if [ "$1" = build ]; then printf "%s\\n" "$@" >> builds; fi\n'
                'for arg do if [ "$arg" = Example.Broken ]; then exit 1; fi; done\n'
            )
            lake.chmod(0o755)
            for name in (".lake/build/bin/wasm-pages", "target/release/silmaril-project"):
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
            targets = (root / "builds").read_text().splitlines()
            self.assertEqual(targets.count("build"), 1)
            self.assertEqual(targets[:4], ["build", "--wfail", "ProjectSelfTest", "Example.NewRoot"])
            for target in (
                "wasm-pages", "Silmaril.Containers.HttpServe.Thms", "elf-pages",
                "Silmaril.Elf.Staged.Pinned.ZlibChecksums.Contracts", "sqlelf-pages",
            ):
                self.assertIn(target, targets)
            with tarfile.open(archive) as tar:
                self.assertTrue(tar.getmember("_site/.silmaril-project-bin").mode & 0o111)
                self.assertIn("_site/acceptor-runs.json", tar.getnames())
                self.assertNotIn("_site/explore-assets/keep", tar.getnames())
            self.assertEqual(list(root.glob(".pages.*")), [])

            # Neither a missing root list nor a failed build may use a stale dump or binary.
            previous = archive.read_bytes()
            for contents in ('modules = []', 'modules = ["Example.Broken"]'):
                manifest.write_text(contents)
                result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn(b"silmaril-project dump", result.stdout)
                self.assertNotIn(b".lake/build/bin/wasm-pages", result.stdout)
                self.assertEqual(archive.read_bytes(), previous)
                self.assertEqual(list(root.glob(".pages.*")), [])
            manifest.write_text('modules = ["ProjectSelfTest"]')

            # A failed parallel renderer must stop indexing and publication.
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

            # A present but failing compressor must not turn into a gzip retry.
            pigz = root / "pigz"
            pigz.write_text('#!/bin/sh\necho "$@" > args\necho partial\nexit 1\n')
            pigz.chmod(0o755)
            result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual((root / "args").read_text().split(), ["-1", "-p", "4"])
            self.assertEqual(archive.read_bytes(), previous)
            self.assertEqual(list(root.glob(".pages.*")), [])
            pigz.unlink()

            # Simulate tar failing partway through writing the compressed archive.
            tar_cmd = root / "tar"
            tar_cmd.write_text('#!/bin/sh\necho partial > "$2"\nexit 1\n')
            tar_cmd.chmod(0o755)
            result = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(archive.read_bytes(), previous)
            self.assertEqual(list(root.glob(".pages.*")), [])

            # Force the size fallback with a sparse file. Failed recompression
            # must not install the oversized archive either.
            tar_cmd.write_text(
                '#!/bin/sh\n'
                'echo "$1" >> attempts\n'
                'if [ "$1" = -cf ]; then\n'
                '  exec dd if=/dev/null of="$2" bs=1 seek=268435457 2>/dev/null\n'
                'fi\n'
                'if [ "$FAIL_FALLBACK" = yes ]; then exit 1; fi\n'
                'exec "$REAL_TAR" "$@"\n'
            )
            result = subprocess.run(cmd, cwd=root, env={**env, "FAIL_FALLBACK": "yes"}, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual((root / "attempts").read_text().splitlines(), ["-cf", "-czf"])
            self.assertEqual(archive.read_bytes(), previous)
            self.assertEqual(list(root.glob(".pages.*")), [])

            retry_env = {**env, "REAL_TAR": shutil.which("tar")}
            result = subprocess.run(cmd, cwd=root, env=retry_env, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            with tarfile.open(archive, "r:gz") as tar:
                self.assertIn("_site/acceptor-runs.json", tar.getnames())
            self.assertEqual(list(root.glob(".pages.*")), [])
            self.assertEqual(sentinel.read_text(), "unmarked")
            self.assertEqual(set(site.rglob("*")), {sentinel.parent, sentinel})
