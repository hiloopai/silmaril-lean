"""Test macOS setup file operations and shell entry points without a BN installation."""

from contextlib import redirect_stdout, redirect_stderr
import io
import json
import os
from pathlib import Path
import plistlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

PLUGIN = Path(__file__).resolve().parents[3] / "tools/binja-silmaril"
sys.path.insert(0, str(PLUGIN))

from silmaril_bn.macos_setup import find_app, install_link, main, read_app_version, uninstall_link, update_settings
from silmaril_bn.runner import SETTING


def app_fixture(root):
    app = root / "Binary Ninja Test.app"
    info = app / "Contents/Info.plist"
    info.parent.mkdir(parents=True)
    info.write_bytes(plistlib.dumps({
        "CFBundleIdentifier": "com.vector35.binaryninja",
        "CFBundleShortVersionString": "5.3.9434",
        "CFBundleVersion": "9434",
    }, fmt=plistlib.FMT_BINARY))
    return app


class MacosSetupTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.settings = self.root / "BN User/settings.json"
        self.exporter = self.root / "Silmaril Checkout/.lake/build/bin/silmaril-parse"
        self.link = self.settings.parent / "plugins/silmaril"
        self.source = self.root / "plugin source"
        self.source.mkdir()

    def test_create_idempotent_settings_and_uninstall(self):
        self.assertIsNone(update_settings(self.settings, self.exporter))
        original = self.settings.read_bytes()
        self.assertEqual(json.loads(original), {SETTING: str(self.exporter.resolve())})
        self.assertEqual(self.settings.stat().st_mode & 0o777, 0o600)
        self.assertIsNone(update_settings(self.settings, self.exporter))
        self.assertEqual(self.settings.read_bytes(), original)
        self.assertFalse(list(self.settings.parent.glob("*.bak")))
        backup = update_settings(self.settings)
        self.assertEqual(backup.read_bytes(), original)
        self.assertEqual(json.loads(self.settings.read_bytes()), {})
        self.assertIsNone(update_settings(self.settings))
        self.assertEqual(len(list(self.settings.parent.glob("*.bak"))), 1)

    def test_settings_preserve_other_keys_and_backup_original_bytes(self):
        self.settings.parent.mkdir(parents=True)
        original = b'{"ui.theme": "Dark", "loader.options": {"x": [1, true]}, "format": 3}\n'
        self.settings.write_bytes(original)
        self.settings.chmod(0o640)
        backup = update_settings(self.settings, self.exporter)
        self.assertRegex(backup.name, r"settings\.json\.\d{8}T\d+Z\.bak")
        self.assertEqual(backup.read_bytes(), original)
        self.assertEqual(self.settings.stat().st_mode & 0o777, 0o640)
        self.assertEqual(json.loads(self.settings.read_bytes()), dict(json.loads(original), **{SETTING: str(self.exporter)}))
        update_settings(self.settings)
        self.assertEqual(json.loads(self.settings.read_bytes()), json.loads(original))

    def test_settings_keep_checkout_symlink(self):
        self.exporter.parent.mkdir(parents=True)
        target = self.root / "nix-store-parser"
        target.touch()
        self.exporter.symlink_to(target)
        update_settings(self.settings, self.exporter)
        self.assertEqual(json.loads(self.settings.read_bytes())[SETTING], str(self.exporter))

    def test_invalid_settings_block_install_without_side_effects(self):
        self.settings.parent.mkdir(parents=True)
        for raw in (b"{corrupt", b"[]", b"\xff"):
            with self.subTest(raw=raw):
                self.settings.write_bytes(raw)
                stderr = io.StringIO()
                with redirect_stderr(stderr), self.assertRaises(SystemExit) as exc:
                    main(["install", str(self.settings.parent), str(self.source), str(self.exporter)])
                self.assertEqual(exc.exception.code, 1)
                self.assertIn("JSON", stderr.getvalue())
                self.assertEqual(self.settings.read_bytes(), raw)
                self.assertFalse(self.link.parent.exists())
                self.assertFalse(list(self.settings.parent.glob("*.bak")))

    def test_install_relink_and_uninstall_symlink(self):
        self.assertIsNone(install_link(self.link, self.source))
        stamp = self.link.lstat().st_mtime_ns
        self.assertIsNone(install_link(self.link, self.source))
        self.assertEqual(self.link.lstat().st_mtime_ns, stamp)
        other = self.root / "second checkout"
        other.mkdir()
        install_link(self.link, other)
        self.assertEqual(self.link.resolve(), other.resolve())
        other.rmdir()
        self.assertTrue(self.link.is_symlink())
        self.assertTrue(uninstall_link(self.link))
        self.assertFalse(uninstall_link(self.link))
        self.assertTrue(self.source.is_dir())

    def test_force_backs_up_real_directory_and_uninstall_keeps_real_directory(self):
        self.link.mkdir(parents=True)
        marker = self.link / "keep.txt"
        marker.write_text("keep")
        self.assertFalse(uninstall_link(self.link))
        with self.assertRaisesRegex(ValueError, "--force"):
            install_link(self.link, self.source)
        self.assertEqual(marker.read_text(), "keep")
        backup = install_link(self.link, self.source, force=True)
        self.assertEqual(backup.parent, self.settings.parent)
        self.assertEqual((backup / marker.name).read_text(), "keep")
        self.assertTrue(self.link.is_symlink())
        with redirect_stdout(io.StringIO()):
            main(["uninstall", str(self.settings.parent)])
        self.assertTrue((backup / marker.name).is_file())
        self.assertFalse(self.link.is_symlink())

    def test_app_bundle_version_and_explicit_location(self):
        app = app_fixture(self.root)
        self.assertEqual(find_app(app), app.resolve())
        self.assertEqual(read_app_version(app), ("5.3.9434", "9434"))
        with self.assertRaisesRegex(ValueError, "--app"):
            find_app(self.root / "Missing.app")


class MacosShellTests(unittest.TestCase):
    scripts = ("setup-macos.sh", "open-in-binja-macos.sh")

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.env = dict(os.environ, PATH=f"{self.bin}{os.pathsep}{os.environ['PATH']}")

    def shim(self, name, body):
        path = self.bin / name
        path.write_text("#!/bin/bash\nset -eu\n" + body)
        path.chmod(0o755)

    def test_shell_syntax_and_linux_guard(self):
        self.shim("uname", "printf '%s\\n' Linux\n")
        for name in (*self.scripts, "macos-common.sh"):
            with self.subTest(name=name):
                subprocess.run(["bash", "-n", PLUGIN / name], check=True)
        for name in self.scripts:
            with self.subTest(name=name):
                result = subprocess.run([PLUGIN / name], env=self.env, text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("requires macOS (Darwin)", result.stderr)

    def fake_mac(self):
        self.checkout = self.root / "Si lmaril"
        self.plugin = self.checkout / "tools/binja-silmaril"
        shutil.copytree(PLUGIN, self.plugin, ignore=shutil.ignore_patterns("__pycache__"))
        self.app = app_fixture(self.root)
        self.user = self.root / "BN User"
        self.demo = self.root / "Demo"
        self.demo.mkdir()
        self.fixture = self.checkout / "examples/dyn/pinned/hello-gcc"
        self.fixture.parent.mkdir(parents=True)
        self.fixture.write_bytes(b"fixture")
        self.opened = self.root / "opened"
        self.log = self.root / "commands"
        self.env.update(
            HOME=str(self.root), BINARYNINJA_APP=str(self.app), BN_USER_DIRECTORY=str(self.user),
            SILMARIL_TEST_DEMO=str(self.demo), SILMARIL_TEST_PYTHON=sys.executable,
            SILMARIL_TEST_LOG=str(self.log), SILMARIL_TEST_OPEN=str(self.opened),
        )
        self.env.pop("PYTHONPATH", None)
        self.shim("uname", "printf '%s\\n' Darwin\n")
        self.shim("open", """printf '%s\\n' "$@" > "$SILMARIL_TEST_OPEN"\n""")
        self.shim("lake", """printf 'lake %s\\n' "$*" >> "$SILMARIL_TEST_LOG"\n""")
        self.shim("python3", """
if [[ "${1:-}" == -m && "${2:-}" == unittest ]]; then
    printf 'unittest %s\\n' "$*" >> "$SILMARIL_TEST_LOG"
elif [[ "${1:-}" == -m && "${2:-}" == silmaril_bn.macos_setup && "${3:-}" == demo-dir ]]; then
    printf '%s\\n' "$SILMARIL_TEST_DEMO"
else
    exec "$SILMARIL_TEST_PYTHON" -S "$@"
fi
""")
        exporter = self.checkout / ".lake/build/bin/silmaril-parse"
        exporter.parent.mkdir(parents=True)
        exporter.write_text("""#!/bin/bash
set -eu
[[ "$1" == --format && "$2" == auto && "$3" == --json ]]
"$SILMARIL_TEST_PYTHON" - "$4" <<'PYDOC'
import json, pathlib, sys
path = pathlib.Path(sys.argv[1])
size = path.stat().st_size
fmt = "email" if path.suffix == ".eml" else "elf"
row = dict(offset=0, length=size, kind="decoded", name=fmt, coverage="decoded")
print(json.dumps(dict(
    schema="silmaril.parse-tree.v1", file=dict(path=str(path), size=size), format=fmt,
    byte_exact=True, tokens=[dict(row, node=1)], coverage=[row],
    cst_nodes=[dict(row, id=i, parent=p, first_token=0, token_count=1)
               for i, p in [(0, None), (1, 0)]],
    morphisms=[dict(row, source=fmt, target="header")],
)))
PYDOC
""")
        exporter.chmod(0o755)
        return exporter

    def run_script(self, name, *args):
        result = subprocess.run([self.plugin / name, *args], env=self.env, cwd=self.root,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_setup_gui_only_build_install_rerun_and_uninstall(self):
        exporter = self.fake_mac()
        # An explicit bundle takes precedence over an invalid environment override.
        self.env["BINARYNINJA_APP"] = str(self.root / "Missing.app")
        self.env["BN_USER_DIRECTORY"] = str(self.root / "Other User")
        override = ("--app", self.app, "--bn-user-dir", self.user)
        output = self.run_script("setup-macos.sh", *override, "--open")
        self.assertIn("--install-python-api", output)
        self.assertIn("5.3.9434 (build 9434)", output)
        self.assertEqual(self.opened.read_text().splitlines(), ["-a", str(self.app), str(self.fixture)])
        self.assertTrue((self.demo / "hello-gcc.parse-tree.json").is_file())
        self.assertEqual(json.loads((self.demo / "sample.eml.parse-tree.json").read_bytes())["format"], "email")
        self.assertEqual((self.user / "plugins/silmaril").resolve(), self.plugin)
        settings = self.user / "settings.json"
        self.assertEqual(json.loads(settings.read_bytes()), {SETTING: str(exporter)})
        self.run_script("setup-macos.sh", *override, "--skip-build")
        calls = self.log.read_text().splitlines()
        self.assertEqual(calls.count("lake build --wfail silmaril-parse"), 1)
        self.assertEqual(sum(line.startswith("unittest ") for line in calls), 2)
        self.assertFalse(list(self.user.glob("settings.json.*.bak")))
        self.run_script("setup-macos.sh", "--uninstall", "--bn-user-dir", self.user)
        self.assertFalse((self.user / "plugins/silmaril").is_symlink())
        self.assertEqual(json.loads(settings.read_bytes()), {})

    def test_bundle_headless_install_demo_and_quick_open(self):
        self.fake_mac()
        resources = self.app / "Contents/Resources"
        package = resources / "python/binaryninja"
        package.mkdir(parents=True)
        (package / "__init__.py").write_text("def core_version(): return '5.3.9434'\n")
        installer = resources / "scripts/install_api.py"
        installer.parent.mkdir()
        installer.write_text("""
import os, sys
assert sys.argv[1:] == ['--silent']
with open(os.environ['SILMARIL_TEST_LOG'], 'a') as f:
    print('called install_api.py --silent', file=f)
""")
        # The standalone annotator is exercised with a view double in test_plugin.
        (self.plugin / "annotate_bndb.py").write_text("""
import binaryninja
import json
from pathlib import Path
import sys
assert binaryninja.core_version() == '5.3.9434'
assert sys.argv[2] == '--json' and sys.argv[4] == '--out'
assert json.loads(Path(sys.argv[3]).read_bytes())['schema'] == 'silmaril.parse-tree.v1'
Path(sys.argv[5]).write_bytes(b'mock bndb')
""")
        args = ("--skip-build", "--install-python-api", "--open")
        output = self.run_script("setup-macos.sh", *args)
        self.assertIn("Headless smoke test wrote", output)
        self.assertIn("called install_api.py --silent", self.log.read_text())
        demo = self.demo / "hello-gcc.bndb"
        self.assertEqual(demo.read_bytes(), b"mock bndb")
        self.assertEqual((self.demo / "sample.eml.bndb").read_bytes(), b"mock bndb")
        self.assertEqual(self.opened.read_text().splitlines()[-1], str(demo))
        self.env["PYTHONPATH"] = str(resources / "python")
        output = self.run_script("setup-macos.sh", "--skip-build", "--install-python-api")
        self.assertIn("already installed", output)
        self.assertEqual(self.log.read_text().count("called install_api.py --silent"), 1)
        target = self.root / "Output space/result.bndb"
        self.run_script("open-in-binja-macos.sh", self.fixture, "--json", self.demo / "hello-gcc.parse-tree.json",
                        "--out", target)
        self.assertEqual(self.opened.read_text().splitlines()[-1], str(target))
        self.assertEqual(target.read_bytes(), b"mock bndb")
        message = self.plugin / "fixtures/sample.eml"
        output = self.root / "Output space/sample.eml.bndb"
        self.run_script("open-in-binja-macos.sh", message, "--out", output)
        self.assertEqual(output.read_bytes(), b"mock bndb")
        self.assertEqual(json.loads(output.with_suffix(".parse-tree.json").read_bytes())["format"], "email")

    def test_quick_open_gui_email_uses_the_eml_view(self):
        self.fake_mac()
        message = self.plugin / "fixtures/sample.eml"
        output = self.run_script("open-in-binja-macos.sh", message)
        self.assertEqual(output, "")
        self.assertEqual(self.opened.read_text().splitlines()[-1], str(message))

    def test_quick_open_gui_fallback_keeps_sidecar(self):
        self.fake_mac()
        out = self.root / "Output space/result.bndb"
        output = self.run_script("open-in-binja-macos.sh", self.fixture, "--out", out)
        sidecar = out.with_suffix(".parse-tree.json")
        self.assertIn(str(sidecar), output)
        self.assertEqual(json.loads(sidecar.read_bytes())["file"]["size"], 7)
        self.assertFalse(out.exists())
        self.assertEqual(self.opened.read_text().splitlines()[-1], str(self.fixture))
