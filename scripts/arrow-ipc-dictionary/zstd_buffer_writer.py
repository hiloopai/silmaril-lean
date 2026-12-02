"""Check Lean's Arrow BUFFER/ZSTD writer fixture with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
SHA256 = "c0900cac281db6c5f52bb0d36324af81cbd94bac8f7b80a3d1545649998dfec1"


def check_wire(ipc, raw):
    zstd = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
    [(kind, _, start, length, _, descriptors)] = zstd["frames"](ipc, feature=2)
    assert kind == 3 and length == 128
    assert descriptors == [(0, 0), (0, 21), (24, 10), (40, 84)]
    body = ipc[start : start + length]
    empty, run, literal, stored = [body[offset : offset + size] for offset, size in descriptors]
    assert not empty
    assert literal == struct.pack("<q", -1) + b"\xfd\xff"
    assert body[21:24] == bytes(3) and body[34:40] == bytes(6) and body[124:128] == bytes(4)

    codec = pa.Codec("zstd")
    for wire, expected, block_kind in [(run, bytes(64), 1), (stored, raw, 0)]:
        assert struct.unpack_from("<q", wire)[0] == len(expected)
        frame = wire[8:]
        assert frame[:5] == bytes.fromhex("28b52ffda0")
        assert struct.unpack_from("<I", frame, 5)[0] == len(expected)
        assert int.from_bytes(frame[9:12], "little") == len(expected) * 8 + block_kind * 2 + 1
        assert zstd["block_types"](frame) == {block_kind}
        assert codec.decompress(frame, len(expected)).to_pybytes() == expected
    assert len(run) - 8 < 64  # The frame itself shrinks the run.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    ipc = args.fixture.read_bytes()
    assert hashlib.sha256(ipc).hexdigest() == SHA256
    values = [-(2**31), 0, 2**31 - 1, *range(13)]
    check_wire(ipc, struct.pack("<16i", *values))
    values[1] = None
    with pa.ipc.open_stream(ipc) as reader:
        assert reader.schema == pa.schema([
            pa.field("repeated", pa.int32(), nullable=False),
            pa.field("nullable", pa.int32()),
        ])
        [batch] = list(reader)
    assert batch[0].to_pylist() == [0] * 16
    assert batch[1].to_pylist() == values
    print(f"PyArrow 26.0.1 verified Arrow IPC schema, RLE and raw ZSTD blocks, literals and nulls ({SHA256})")


if __name__ == "__main__":
    main()
