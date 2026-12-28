#!/usr/bin/env python3
"""Replay canonical validation and optionally bind it to the two matrix ELFs."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS / "sqlite-leaf-bundle"))
from check import elf, lean_artifact, lean_extent, pure  # noqa: E402

CHECKS = "Silmaril.Elf.LeafBundle.Canonical.Checks"
REPLAY = (
    "Silmaril.Proofs.X86.PureLeaf.Canonical.Sound",
    "Silmaril.X86.PureLeaf.Canonical.Thms",
    "Silmaril.Proofs.Elf.LeafBundle.Canonical.Sound",
    "Silmaril.Elf.LeafBundle.Canonical.Thms",
    CHECKS,
)


def bind(matrix, out):
    pins = json.loads(pure.TIMEOUT_PINS.read_text(encoding="utf-8"))
    symbol = pins["symbol"]
    source = f"""module

import {CHECKS}

open Silmaril.Elf.LeafBundle
open Silmaril.Elf.LeafBundle.Canonical.Checks

"""
    for compiler in ("gcc", "clang"):
        profile = f"matrix-3.54.1-{compiler}"
        pin = pins["profiles"][profile]
        artifact = {"id": profile, "sha256": pin["elf_sha256"], "kind": "shared"}
        path = matrix / pin["path"]
        macros = pure.pinned_file(path.with_name("macros.txt"), pin["macros_sha256"])
        if re.search(rb"^#define SQLITE_ENABLE_(SETLK_TIMEOUT|API_ARMOR)(?:\s|$)", macros, re.M):
            raise ValueError(f"{profile}: timeout or API armor is enabled")
        observed = elf.Elf(path.read_bytes(), artifact).symbols([symbol])[symbol]
        extent, body = observed["extent"], observed["bytes"]
        if (extent["symbolIndex"], extent["address"], extent["fileOffset"], extent["size"],
                sha256(bytes(body)).hexdigest()) != (
                pin["index"], pin["address"], pin["file_offset"], pin["size"], pin["body_sha256"]):
            raise ValueError(f"{profile}: function extent or body digest differs from the pin")
        relocated = str(observed["hasRelocation"]).lower()
        source += f"""example : artifact .{compiler} = {lean_artifact(artifact)} := by decide +kernel
example : slice .{compiler} = ⟨{lean_extent(extent)}, {body}, {relocated}⟩ := by
  decide +kernel

"""
        print(f"{profile}: pinned ELF, macro profile and executable symbol slice verified", flush=True)
    pure.check_module(out, "CanonicalTimeoutReceipts", source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=Path, help="root of the existing #5510 build tree")
    parser.add_argument("--out", type=Path, help="retain the host binding evidence")
    args = parser.parse_args()
    if args.out and not args.matrix:
        parser.error("--out requires --matrix")

    pure.run(pure.LAKE, "build", "--wfail", f"+{CHECKS}")
    lean_path = os.pathsep.join(filter(None, [str(pure.ROOT), os.getenv("LEAN_PATH")]))
    pure.run(pure.LAKE, "env", "bash", TOOLS / "compiler-explorer/replay-modules.sh",
             *REPLAY, env=dict(os.environ, LEAN_PATH=lean_path))
    if args.matrix:
        if args.out:
            out = args.out.resolve()
            out.mkdir(parents=True, exist_ok=True)
            bind(args.matrix, out)
        else:
            with TemporaryDirectory() as scratch:
                bind(args.matrix, Path(scratch))


if __name__ == "__main__":
    main()
