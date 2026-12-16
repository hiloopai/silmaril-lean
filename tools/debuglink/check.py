"""Replay the addNumbers proof, optionally binding it to a local debuglink ELF."""

import argparse
import subprocess
from hashlib import sha256
from io import BytesIO
from pathlib import Path

TARGET = "Silmaril.Machine.X86.Debuglink.Thms"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]


def extract(path: Path) -> bytes:
    from tools.sleigh_vex.region import elf_region, regular_file, require
    from tools.sleigh_vex.replay import ELFTOOLS, SMALL

    source = ELFTOOLS + "test/testfiles_for_unittests/debuglink"
    [(_, length, digest, spans)] = [sample for sample in SMALL if sample[0] == source]
    require(spans == [(None, 0x1149, 24)], "unexpected addNumbers extent")
    with regular_file(path) as f:
        data = f.read(length + 1)
    require(len(data) == length and sha256(data).hexdigest() == digest, "debuglink file mismatch")
    # Resolve a single file-backed executable PT_LOAD on the same snapshot.
    va, size, off = elf_region(BytesIO(data), length, *spans[0])
    require((va, size, off) == (0x1149, 24, 0x1149), "unexpected debuglink mapping")
    return data[off : off + size]


def bind(code: bytes) -> None:
    # Lean compares the extracted literal and applies the public theorem to it.
    source = f"""module
import {TARGET}
open Silmaril.X86 Silmaril.X86.Debuglink
private def mapped : List Byte := {list(code)}
example : mapped = bytes := rfl
example {{m : MState}} {{link : Word}}
    (loaded : Ext.Loaded m.memory m.core.rip mapped) (stack : CallStack m link) :
    ∃ mid t, Ext.Runs link 9 m mid ∧ Ext.step link mid = .returned t ∧ Post m link t :=
  addNumbers loaded stack
"""
    subprocess.run([*LEAN, "--stdin"], input=source, text=True, check=True)
    print(
        f"Bound addNumbers at VA and file offset 0x1149, {len(code)} bytes, "
        f"SHA-256 {sha256(code).hexdigest()}",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, help="also verify the pinned local ELF without executing it")
    args = parser.parse_args()
    try:
        code = extract(args.elf) if args.elf is not None else None
        subprocess.run(["lake", "build", "--wfail", "+" + TARGET], check=True)
        if code is not None:
            bind(code)
        subprocess.run([*LEAN, "tools/debuglink/Check.lean"], check=True)
        subprocess.run(["lake", "env", "leanchecker", "--fresh", TARGET], check=True)
    except (ImportError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Passed native regressions, import and axiom checks, and fresh kernel replay.")


if __name__ == "__main__":
    main()
