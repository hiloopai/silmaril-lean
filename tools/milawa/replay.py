#!/usr/bin/env python3
"""Verify the public Milawa source and fixture pins, then run the Lean replay."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def verified_bytes(pin, path):
    if path is None:
        with urlopen(pin["url"], timeout=30) as stream:
            data = stream.read(pin["bytes"] + 1)
    else:
        with path.open("rb") as stream:
            data = stream.read(pin["bytes"] + 1)
    if len(data) != pin["bytes"] or hashlib.sha256(data).hexdigest() != pin["sha256"]:
        raise ValueError(f"size or SHA-256 mismatch for {path or pin['url']}")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, help="use a local copy of the pinned milawa2.lsp")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--events", type=Path, help="use a local copy of the pinned 100.events")
    inputs.add_argument("--prefix", type=Path, help="use the exact first 2622 bytes of the pinned 100.events")
    args = parser.parse_args()

    pins = json.loads((HERE / "sources.json").read_text(encoding="utf-8"))
    try:
        kernel = verified_bytes(pins["kernel"], args.kernel)
        events = (verified_bytes(pins["prefix"], args.prefix) if args.prefix is not None
                  else verified_bytes(pins["events"], args.events))
    except (OSError, ValueError) as error:
        parser.exit(1, f"milawa replay: {error}\n")

    with tempfile.TemporaryDirectory(prefix="milawa-replay-") as directory:
        source = Path(directory) / "milawa2.lsp"
        fixture = Path(directory) / "inline.events"
        # Lean receives the verified bytes of both inputs directly.
        source.write_bytes(kernel)
        fixture.write_bytes(events)
        return subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             "--run", str(HERE / "Replay.lean"), str(source), str(fixture)],
            cwd=ROOT,
            check=False,
        ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
