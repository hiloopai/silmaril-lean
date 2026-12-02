#!/usr/bin/env python3
"""Replay tracked file and manifest drift in an isolated Lake project."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

EXAMPLE = Path(__file__).resolve().parent
ROOT = EXAMPLE.parents[2]
LAKE = os.environ.get("LAKE", "lake")


def build(directory, target, *, reject=None):
    result = subprocess.run(
        [LAKE, "build", "--wfail", "--no-cache", f"+{target}"], cwd=directory,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
    )
    print(result.stdout, end="", flush=True)
    if reject is None and result.returncode != 0:
        raise SystemExit(f"{target} failed")
    if reject is not None and not (result.returncode != 0 and reject in result.stdout):
        raise SystemExit(f"{target} must reject with {reject!r}")


def instantiate(directory):
    for name in ("source.json", "Snapshot.lean", "Manifest.lean", "lakefile.toml"):
        shutil.copyfile(EXAMPLE / name, directory / name)
    shutil.copyfile(ROOT / "lean-toolchain", directory / "lean-toolchain")
    config = directory / "lakefile.toml"
    config.write_text(config.read_text().replace('"../../.."', json.dumps(str(ROOT))))

    # Reuse the checkout's pinned dependencies and built imports. The scratch
    # project owns its lock file, source inputs and all example outputs.
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    dependency = {
        "type": "path", "name": "silmaril", "scope": "", "dir": str(ROOT),
        "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
        "inherited": False, "copy": False,
    }
    manifest["packages"] = [dependency, *(
        dict(package, inherited=True) for package in manifest["packages"]
    )]
    (directory / "lake-manifest.json").write_text(json.dumps(manifest))
    (directory / ".lake").mkdir()
    (directory / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)


def main():
    subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Formats.Dasl.Json.Elab"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="dasl-tracked-") as tmp:
        directory = Path(tmp)
        instantiate(directory)
        build(directory, "Manifest")

        source = directory / "source.json"
        original = source.read_bytes()
        edited = original.replace(b"null", b"true")
        if original == edited or len(original) != len(edited):
            raise SystemExit("expected a same-length fixture edit")
        source.write_bytes(edited)
        build(directory, "Manifest", reject="Source.TextAt Snapshot.source 0 expected")

        (directory / "Edited.lean").write_text('''module
import Snapshot
import Silmaril.Formats.Dasl.Json.Certificate.Elab
open Silmaril.Formats.Dasl.Json
example : lookup Snapshot [.key "flag"] = some (.bool true) := dasl_path% Snapshot ["flag"]
''')
        with (directory / "lakefile.toml").open("a") as config:
            config.write('\n[[lean_lib]]\nname = "Edited"\n')
        build(directory, "Edited")

        manifest = directory / "Manifest.lean"
        original_manifest = manifest.read_text()
        manifest.write_text(original_manifest.replace("null", "true"))
        build(directory, "Manifest")
        manifest.write_text(original_manifest)
        build(directory, "Manifest", reject="Source.TextAt Snapshot.source 0 expected")
        print("Tracked same-length source edit and separate manifest drift detected.")


if __name__ == "__main__":
    main()
