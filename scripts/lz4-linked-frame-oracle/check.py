#!/usr/bin/env python3
"""Independently check the linked-frame raw payload used by the Lean test.

The frame envelope is assembled and checked by Lean.  liblz4 independently
decodes the second raw block with the first stored block supplied as its
dictionary.  The payload therefore exercises a genuine cross-block match and
the match-overlap rule, rather than merely setting the linked flag.
"""

from ctypes import CDLL, c_char_p, c_int, c_void_p, create_string_buffer
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

PIN = "ebb370ca83af193212df4dcbadcc5d87bc0de2f0"
ROOT = Path(__file__).resolve().parents[2]
SECOND = bytes.fromhex("00 01 00 50 62 63 64 65 66")
FIRST = b"a"
EXPECTED_SECOND = b"aaaabcdef"
WIRE = FIRST + SECOND
WIRE_SHA256 = "129497a22656b57a49c98b9dcc8c1cdbe77720d064dca52ca40eba07c5d513e5"


def run(*command):
    return subprocess.check_output(command, cwd=ROOT)


def build_reference(work):
    source = work / "lz4"
    run("git", "init", "-q", source)
    run("git", "-C", source, "fetch", "-q", "--depth=1", "https://github.com/lz4/lz4.git", PIN)
    run("git", "-C", source, "checkout", "-q", "--detach", "FETCH_HEAD")
    assert run("git", "-C", source, "rev-parse", "HEAD").decode().strip() == PIN
    library = work / "liblz4.so"
    run("cc", "-std=c99", "-O2", "-fPIC", "-shared", source / "lib/lz4.c", "-o", library)
    lib = CDLL(str(library))
    lib.LZ4_decompress_safe_usingDict.argtypes = [c_char_p, c_void_p, c_int, c_int,
                                                   c_char_p, c_int]
    lib.LZ4_decompress_safe_usingDict.restype = c_int
    return lib


def main():
    assert sha256(WIRE).hexdigest() == WIRE_SHA256
    with TemporaryDirectory(prefix="silmaril-lz4-linked-") as folder:
        lib = build_reference(Path(folder))
        output = create_string_buffer(64)
        size = lib.LZ4_decompress_safe_usingDict(
            SECOND, output, len(SECOND), 64, FIRST, len(FIRST))
        assert size == len(EXPECTED_SECOND)
        assert output.raw[:size] == EXPECTED_SECOND
    assert FIRST + EXPECTED_SECOND == b"aaaaabcdef"
    print("liblz4 v1.10.0 linked raw payload: stored history and cross-block overlap passed")


if __name__ == "__main__":
    main()
