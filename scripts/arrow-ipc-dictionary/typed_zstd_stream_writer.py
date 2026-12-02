"""Independently read the Lean-emitted typed ZSTD stream with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
SHA256 = "85a0169b1e5d13288466272e45e04cd15d408161a3289ae0c3dc65e8b14c065b"


def check_buffers(ipc):
    zstd = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
    frames = list(zstd["frames"](ipc, feature=2))
    assert [kind for kind, *_ in frames] == [2, 2, 3, 3]
    assert [length for _, _, _, length, _, _ in frames] == [72, 40, 392, 16]
    codec = pa.Codec("zstd")
    forms = set()
    runs = {}
    base_ids = []
    wire = zstd["WIRE"]
    for frame, (kind, offset, start, length, _, descriptors) in enumerate(frames):
        if kind == 2:
            metadata = ipc[offset + 8:start]
            message = wire["target"](metadata, 0)
            header = wire["table"](metadata, message, 2)
            base_ids.append(wire["scalar"](metadata, header, 0, "<q"))
        previous = 0
        for ordinal, (position, extent) in enumerate(descriptors):
            assert position == (previous + 7) // 8 * 8
            assert position + extent <= length
            assert ipc[start + previous:start + position] == bytes(position - previous)
            previous = position + extent
            if not extent:
                forms.add("empty")
                continue
            declared = struct.unpack_from("<q", ipc, start + position)[0]
            if declared == -1:
                assert extent > 8
                forms.add("literal")
                continue
            forms.add("rle")
            payload = ipc[start + position + 8:start + position + extent]
            assert len(payload) == 13 and len(payload) < declared
            assert payload[:5] == bytes.fromhex("28b52ffda0")
            assert struct.unpack_from("<I", payload, 5)[0] == declared
            assert int.from_bytes(payload[9:12], "little") == declared * 8 + 3
            assert zstd["block_types"](payload) == {1}
            runs[frame, ordinal] = codec.decompress(payload, declared).to_pybytes()
        assert length == (previous + 7) // 8 * 8
        assert ipc[start + previous:start + length] == bytes(length - previous)
    assert base_ids == [1, 0]
    assert forms == {"empty", "literal", "rle"}
    assert runs == {(0, 2): b"z" * 128, (2, 6): bytes(128)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    ipc = args.fixture.read_bytes()
    assert hashlib.sha256(ipc).hexdigest() == SHA256
    check_buffers(ipc)
    # Both writer fixtures use the same independent typed schema and row oracle.
    runpy.run_path(str(SCRIPTS / "typed_lz4_stream_writer.py"))["check_rows"](ipc)
    print(f"PyArrow 26.0.1 read both dictionary value types and verified base and record RLE ({SHA256})")


if __name__ == "__main__":
    main()
