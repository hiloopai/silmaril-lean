"""File and bundle operations for the macOS helpers, testable without Binary Ninja."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import plistlib
import shutil
import stat
import subprocess
import tempfile

from .runner import SETTING, run_parser
from .schema import normalize


def read_app_version(app):
    with (Path(app) / "Contents/Info.plist").open("rb") as source:
        info = plistlib.load(source)
    return str(info.get("CFBundleShortVersionString", "unknown")), str(info.get("CFBundleVersion", "unknown"))


def find_app(explicit=None):
    if explicit:
        app = Path(explicit).expanduser().resolve()
        if not (app / "Contents/Info.plist").is_file():
            raise ValueError(f"Binary Ninja app bundle not found at {app}. Pass --app PATH or set BINARYNINJA_APP.")
        return app
    for app in (Path("/Applications/Binary Ninja.app"), Path.home() / "Applications/Binary Ninja.app"):
        if (app / "Contents/Info.plist").is_file():
            return app.resolve()
    spotlight = shutil.which("mdfind")
    if spotlight:
        try:
            found = subprocess.check_output(
                [spotlight, "kMDItemCFBundleIdentifier == 'com.vector35.binaryninja'"],
                text=True, stderr=subprocess.DEVNULL, timeout=15,
            )
        except (OSError, subprocess.SubprocessError):
            found = ""
        for line in found.splitlines():
            app = Path(line)
            if (app / "Contents/Info.plist").is_file():
                return app.resolve()
    raise ValueError("Binary Ninja.app was not found. Pass --app PATH or set BINARYNINJA_APP.")


def _timestamp():
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")


def _read_settings(path):
    try:
        original = path.read_bytes()
    except FileNotFoundError:
        return None, {}
    try:
        data = json.loads(original)
    except (json.JSONDecodeError, UnicodeError) as exc:
        raise ValueError(f"Invalid JSON in {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError(f"Expected a JSON object in {path}")
    return original, data


def _atomic_write(path, payload, mode=0o600):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".silmaril-", dir=path.parent) as temp:
        staging = Path(temp) / "output"
        with staging.open("wb") as output:
            os.fchmod(output.fileno(), mode)
            output.write(payload)
        os.replace(staging, path)


def update_settings(path, executable=None):
    """Set the checkout executable path, preserving a local symlink if present."""
    path = Path(path).expanduser().resolve()
    original, data = _read_settings(path)
    if executable is None:
        if SETTING not in data:
            return None
        del data[SETTING]
    else:
        value = str(Path(executable).expanduser().absolute())
        if data.get(SETTING) == value:
            return None
        data[SETTING] = value

    backup = None
    mode = 0o600
    if original is not None:
        mode = stat.S_IMODE(path.stat().st_mode)
        backup = path.with_name(f"{path.name}.{_timestamp()}.bak")
        with backup.open("xb") as copy:
            os.fchmod(copy.fileno(), mode)
            copy.write(original)
    _atomic_write(path, (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode("utf-8"), mode)
    return backup


def install_link(link, source, *, force=False):
    link = Path(link)
    source = Path(source).resolve(strict=True)
    if link.is_symlink() and link.resolve() == source:
        return None
    if not link.is_symlink() and link.exists() and (not link.is_dir() or not force):
        raise ValueError(f"{link} already exists. Use --force to back up an existing plugin directory and replace it.")

    backup = None
    link.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".silmaril-", dir=link.parent) as temp:
        staging = Path(temp) / "link"
        staging.symlink_to(source, target_is_directory=True)
        if not link.is_symlink() and link.is_dir():
            # Keep the old copy outside plugins so BN does not load it too.
            backup = link.parent.parent / f"{link.name}.plugin.{_timestamp()}.bak"
            link.rename(backup)
        try:
            os.replace(staging, link)
        except OSError:
            if backup is not None:
                backup.rename(link)
            raise
    return backup


def uninstall_link(link):
    link = Path(link)
    if link.is_symlink():
        link.unlink()
        return True
    return False


def demo_directory():
    path = Path("/tmp/silmaril-binja-demo")
    path.mkdir(mode=0o700, exist_ok=True)
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o022:
        raise ValueError(f"{path} must be a directory owned by you and writable only by you")
    return path


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    app = sub.add_parser("app")
    app.add_argument("override", nargs="?")
    version = sub.add_parser("version")
    version.add_argument("app", type=Path)
    install = sub.add_parser("install")
    install.add_argument("user_dir", type=Path)
    install.add_argument("plugin", type=Path)
    install.add_argument("executable", type=Path)
    install.add_argument("--force", action="store_true")
    uninstall = sub.add_parser("uninstall")
    uninstall.add_argument("user_dir", type=Path)
    sub.add_parser("demo-dir")
    layout = sub.add_parser("parse")
    layout.add_argument("executable", type=Path)
    layout.add_argument("binary", type=Path)
    layout.add_argument("output", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.action == "app":
            print(find_app(args.override or os.environ.get("BINARYNINJA_APP")))
        elif args.action == "version":
            version, build = read_app_version(args.app)
            print(f"Binary Ninja {version} (build {build}) at {args.app}")
        elif args.action == "demo-dir":
            print(demo_directory())
        elif args.action == "parse":
            data = run_parser(args.binary, args.executable)
            artifact = normalize(data)
            if not artifact.byte_exact or not artifact.cst_nodes or not artifact.morphisms:
                raise ValueError("Expected a byte-exact parse tree and parser morphisms")
            _atomic_write(args.output, (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
        else:
            user_dir = args.user_dir.expanduser().resolve()
            settings = user_dir / "settings.json"
            link = user_dir / "plugins" / "silmaril"
            if args.action == "install":
                _read_settings(settings)
                backup = install_link(link, args.plugin, force=args.force)
                if backup:
                    print(f"Previous plugin saved to {backup}")
                backup = update_settings(settings, args.executable)
            else:
                backup = update_settings(settings)
                if uninstall_link(link):
                    print(f"Removed {link}")
                elif link.is_dir():
                    print(f"Existing plugin directory left in place at {link}")
            if backup:
                print(f"Settings backup at {backup}")
    except (OSError, ValueError, plistlib.InvalidFileException, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Silmaril: {exc}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
