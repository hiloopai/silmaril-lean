#!/usr/bin/env python3
"""Check two genuine independent blocks from pinned liblz4 in Lean."""

from ctypes import (CDLL, POINTER, Structure, byref, c_char_p, c_int, c_size_t,
                    c_uint, c_uint64, c_void_p, create_string_buffer)
from hashlib import sha256, shake_256
import json
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RAW = runpy.run_path(str(HERE.parent / "lz4-raw-oracle/check.py"))


class FrameInfo(Structure):
    _fields_ = [("blockSizeID", c_int), ("blockMode", c_int), ("contentChecksumFlag", c_int),
                ("frameType", c_int), ("contentSize", c_uint64), ("dictID", c_uint),
                ("blockChecksumFlag", c_int)]


class Preferences(Structure):
    _fields_ = [("frameInfo", FrameInfo), ("compressionLevel", c_int), ("autoFlush", c_uint),
                ("favorDecSpeed", c_uint), ("reserved", c_uint * 3)]


def build_reference(work):
    source = RAW["checkout_reference"](work)
    library = work / "liblz4-frame.so"
    subprocess.run(["cc", "-std=c99", "-O2", "-fPIC", "-shared",
                    *(source / f"lib/{part}.c" for part in ("lz4", "lz4hc", "lz4frame", "xxhash")),
                    "-o", library], check=True)
    lib = CDLL(str(library))
    signatures = {
        "LZ4F_getVersion": (c_uint, []),
        "LZ4F_isError": (c_uint, [c_size_t]),
        "LZ4F_compressFrameBound": (c_size_t, [c_size_t, POINTER(Preferences)]),
        "LZ4F_compressFrame": (c_size_t, [c_void_p, c_size_t, c_char_p, c_size_t, POINTER(Preferences)]),
        "LZ4F_createDecompressionContext": (c_size_t, [POINTER(c_void_p), c_uint]),
        "LZ4F_decompress": (c_size_t,
                           [c_void_p, c_void_p, POINTER(c_size_t), c_char_p, POINTER(c_size_t), c_void_p]),
        "LZ4F_freeDecompressionContext": (c_size_t, [c_void_p]),
    }
    for name, (result, args) in signatures.items():
        function = getattr(lib, name)
        function.restype = result
        function.argtypes = args
    return lib


def produce(lib, plain, checks):
    # 4 = max64KB; 1 = independent; optional content size and both checksums.
    prefs = Preferences(FrameInfo(4, 1, int(checks), 0, len(plain) if checks else 0, 0, int(checks)))
    capacity = lib.LZ4F_compressFrameBound(len(plain), byref(prefs))
    output = create_string_buffer(capacity)
    count = lib.LZ4F_compressFrame(output, capacity, plain, len(plain), byref(prefs))
    assert not lib.LZ4F_isError(count) and count <= capacity
    return output.raw[:count]


def inspect(frame, expected, checks):
    assert frame[:4] == bytes.fromhex("04224d18") and frame[5] == 0x40
    assert frame[4] == (0x7C if checks else 0x60)
    start = 15 if checks else 7
    if checks:
        assert struct.unpack_from("<Q", frame, 6)[0] == expected
    blocks = []
    cursor = start
    while True:
        tag, = struct.unpack_from("<I", frame, cursor)
        cursor += 4
        if tag == 0:
            break
        size = tag & 0x7FFFFFFF
        blocks.append((bool(tag >> 31), size))
        cursor += size + (4 if checks else 0)
    assert cursor + (4 if checks else 0) == len(frame)
    assert len(blocks) == 2
    assert blocks[0][0] is False and 0 < blocks[0][1] < 65536
    assert blocks[1] == (True, expected - 65536)
    return blocks


def reference_decode(lib, frame, expected):
    context = c_void_p()
    assert lib.LZ4F_createDecompressionContext(byref(context), lib.LZ4F_getVersion()) == 0
    try:
        output = create_string_buffer(expected)
        read, written = c_size_t(len(frame)), c_size_t(expected)
        status = lib.LZ4F_decompress(context, output, byref(written), frame, byref(read), None)
        assert status == 0 and read.value == len(frame) and written.value == expected
        return output.raw
    finally:
        lib.LZ4F_freeDecompressionContext(context)


def main():
    plain = b"a" * 65536 + shake_256(b"silmaril independent LZ4 stored block").digest(1024)
    hashes = {"decoded": sha256(plain).hexdigest()}
    with TemporaryDirectory(prefix="silmaril-lz4-frame-") as directory:
        work = Path(directory)
        lib = build_reference(work)
        for name, checks in (("all_checks", True), ("no_optional_fields", False)):
            frame = produce(lib, plain, checks)
            blocks = inspect(frame, len(plain), checks)
            assert reference_decode(lib, frame, len(plain)) == plain
            source, target = work / "input.lz4", work / "output.bin"
            source.write_bytes(frame)
            target.unlink(missing_ok=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", HERE / "Interop.lean", source, target, str(len(plain)), str(len(blocks))],
                           cwd=ROOT, check=True)
            assert target.read_bytes() == plain
            hashes[name] = sha256(frame).hexdigest()
            print(f"{name}: {blocks[0][1]} compressed and {blocks[1][1]} stored bytes; "
                  f"liblz4 and Lean consumed the frame and returned {len(plain)} exact bytes")
    assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes


if __name__ == "__main__":
    main()
