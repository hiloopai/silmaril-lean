#!/usr/bin/env python3
"""Decode actual Lean-emitted stored frames with pinned liblz4."""

from hashlib import sha256, shake_256
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REFERENCE = runpy.run_path(str(HERE / "check.py"))
BLOCK_SIZE = 64 * 1024
PINS = {
    "empty": "76de7ad02d47a91e24fb852694f3fba70378e5a6637958e46fdebd25fbc4f16d",
    "exact-block": "1f2a4110b6eff82c168252b76b01ce327a58e2b69843a62142608b6e79e9ad42",
    "two-full-and-tail": "39430bd35e7e4df45c7d4092024ccd243b26996738673d2e7eba14a601db87fc",
}


def inspect(wire, plain):
    assert wire[:6] == bytes.fromhex("04224d187c40")
    assert struct.unpack_from("<Q", wire, 6) == (len(plain),)
    cursor = 15
    count = 0
    for start in range(0, len(plain), BLOCK_SIZE):
        chunk = plain[start:start + BLOCK_SIZE]
        assert struct.unpack_from("<I", wire, cursor) == ((1 << 31) + len(chunk),)
        payload = cursor + 4
        assert wire[payload:payload + len(chunk)] == chunk
        cursor = payload + len(chunk) + 4
        count += 1
    assert wire[cursor:cursor + 4] == b"\0" * 4
    assert cursor + 8 == len(wire) == 23 + len(plain) + 8 * count
    return count


def main():
    cases = {
        "empty": b"",
        "exact-block": shake_256(b"silmaril LZ4 full stored block").digest(BLOCK_SIZE),
        "two-full-and-tail": b"a" * BLOCK_SIZE + bytes(range(256)) * 256 + b"\x00tail\xff",
    }
    hashes = {}
    with TemporaryDirectory(prefix="silmaril-lz4-frame-writer-") as directory:
        work = Path(directory)
        lib = REFERENCE["build_reference"](work)
        for label, plain in cases.items():
            source, target = work / f"{label}.bin", work / f"{label}.lz4"
            source.write_bytes(plain)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                            "-DwarningAsError=true", "--run", HERE / "Emit.lean", source, target],
                           cwd=ROOT, check=True)
            wire = target.read_bytes()
            count = inspect(wire, plain)
            # This exact-length decode validates the header, block and content checksums.
            assert REFERENCE["reference_decode"](lib, wire, len(plain)) == plain
            hashes[label] = sha256(wire).hexdigest()
            print(f"{label}: {count} stored blocks, {len(wire)} bytes, SHA-256 {hashes[label]}")
    assert hashes == PINS, hashes


if __name__ == "__main__":
    main()
