#!/usr/bin/env python3
"""Inspect and decode actual mixed independent-block Lean output with pinned liblz4."""

from hashlib import sha256, shake_256
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REFERENCE = runpy.run_path(str(HERE / "check.py"))
STORED = runpy.run_path(str(HERE / "check_writer.py"))
WIDTH = STORED["BLOCK_SIZE"]
MIXED_PIN = "0daf1b2fe832f3cb2c1d968bb1e1bba87ce223491bf6a41e7b1f5d1bc0ba742f"


def inspect(wire, plain):
    assert wire[:6] == bytes.fromhex("04224d187c40")
    assert struct.unpack_from("<Q", wire, 6) == (len(plain),)
    cursor = 15
    blocks = []
    for start in range(0, len(plain), WIDTH):
        source = plain[start:start + WIDTH]
        word, = struct.unpack_from("<I", wire, cursor)
        stored, size = bool(word >> 31), word & 0x7FFFFFFF
        payload = wire[cursor + 4:cursor + 4 + size]
        assert len(payload) == size
        if stored:
            assert payload == source
        else:
            # Inspect the raw match sequence and its five mandatory final literals.
            assert payload[:4] == bytes([0x1F, source[0], 1, 0])
            final = payload[4:].index(0xE7) + 5
            assert payload[4:final] == bytes([0xFF]) * 256 + bytes([0xE7])
            assert 4 + 15 + sum(payload[4:final]) == len(source) - 6
            assert payload[final:] == bytes([0x50]) + source[-5:]
            assert size < len(source)
        cursor += 8 + size
        blocks.append((stored, size))
    assert wire[cursor:cursor + 4] == bytes(4)
    assert cursor + 8 == len(wire)
    return blocks


def main():
    plain = b"a" * WIDTH + shake_256(b"silmaril independent stored fallback").digest(WIDTH) + b"z" * WIDTH
    cases = [
        ("empty", b"", [], STORED["PINS"]["empty"]),
        ("mixed", plain, [(False, 267), (True, WIDTH), (False, 267)], MIXED_PIN),
    ]
    with TemporaryDirectory(prefix="silmaril-lz4-run-frame-") as directory:
        work = Path(directory)
        lib = REFERENCE["build_reference"](work)
        for label, original, expected, pin in cases:
            source, target = work / f"{label}.bin", work / f"{label}.lz4"
            source.write_bytes(original)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", HERE / "EmitCompressed.lean", source, target], cwd=ROOT, check=True)
            wire = target.read_bytes()
            blocks = inspect(wire, original)
            assert blocks == expected
            assert REFERENCE["reference_decode"](lib, wire, len(original)) == original
            digest = sha256(wire).hexdigest()
            print(f"{label}: {blocks}, {len(wire)} bytes, SHA-256 {digest}")
            assert digest == pin


if __name__ == "__main__":
    main()
