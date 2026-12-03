#!/usr/bin/env python3
"""Regenerate or verify the three pinned SQLite HDD stores from one producer ELF."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tomllib


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CANDIDATE = "tools/hdd-sqlite/pilot.elf.json"
GENERATOR = REPO / "tools/lean-hdd/lean_hdd.py"
SECTORS = (512, 1024, 4096)
LEAF_BYTES = 32768
FANOUT = 4
SOURCE_ID = "sqlite-3.54.1-linux-amd64"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("generate", "verify"))
    parser.add_argument("input", type=Path, help="libsqlite3.so from the pinned Docker producer")
    parser.add_argument("--stores", type=Path, default=HERE / "stores")
    args = parser.parse_args()

    candidate = json.loads((REPO / CANDIDATE).read_text(encoding="utf-8"))
    with args.input.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
        size = source.tell()
    if digest != candidate["sha256"] or size != candidate["file_size"]:
        parser.error(f"{args.input}: expected {candidate['file_size']} bytes with SHA-256 {candidate['sha256']}")

    provenance = {
        "artifact": "libsqlite3.so",
        "candidate": CANDIDATE,
        "producer": "tools/hdd-sqlite/build.sh",
        "sha256": digest,
        "sqlite_version": "3.54.1",
        "target": "linux/amd64",
    }

    if args.mode == "generate" and any((args.stores / str(s)).exists() for s in SECTORS):
        parser.error(f"{args.stores}: select an output directory without existing stores")

    for sector in SECTORS:
        store = args.stores / str(sector)
        name = f"SqliteS{sector}"
        command = [sys.executable, "-B", str(GENERATOR), args.mode, str(args.input), str(store)]
        if args.mode == "generate":
            command.extend(("--name", name, "--page-size", str(sector),
                            "--leaf-bytes", str(LEAF_BYTES), "--fanout", str(FANOUT),
                            "--layout", "hierarchical", "--source-id", SOURCE_ID))
            for key, value in provenance.items():
                command.extend(("--provenance", f"{key}={value}"))
        else:
            with (store / "Store.toml").open("rb") as manifest:
                metadata = tomllib.load(manifest)
            layout = metadata["layout"]
            if (
                metadata["name"] != name
                or metadata["source"]["identity"] != SOURCE_ID
                or metadata["provenance"] != provenance
                or layout["mode"] != "hierarchical"
                or (layout["page_size"], layout["leaf_bytes"], layout["fanout"]) != (sector, LEAF_BYTES, FANOUT)
            ):
                parser.error(f"{store}: generation settings differ from the pinned fixture")
        print(f"{args.mode} {sector}-byte sectors", flush=True)
        subprocess.run(command, check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"SQLite HDD fixture: {error}")
