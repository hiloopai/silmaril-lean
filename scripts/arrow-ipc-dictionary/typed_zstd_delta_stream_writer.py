"""Check the Lean-emitted typed BUFFER/ZSTD append stream with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
SHA256 = "3302ee1826a418be167a98eca5530d4d5094d43a26bbc95fa84c6e45ad281b00"


def check_buffers(ipc):
    zstd = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
    dictionary_header = runpy.run_path(str(SCRIPTS / "fixtures.py"))["dictionary_header"]
    codec = pa.Codec("zstd")
    events, forms, runs = [], set(), {}
    for ordinal, (kind, offset, start, length, _, descriptors) in enumerate(
        zstd["frames"](ipc, feature=2, deltas=True)
    ):
        events.append(dictionary_header(ipc[offset + 8:start]) if kind == 2 else "record")
        end = 0
        for buffer, (position, extent) in enumerate(descriptors):
            assert position == (end + 7) // 8 * 8 and position + extent <= length
            assert ipc[start + end:start + position] == bytes(position - end)
            end = position + extent
            if not extent:
                forms.add("empty")
                continue
            declared = struct.unpack_from("<q", ipc, start + position)[0]
            payload = ipc[start + position + 8:start + end]
            if declared == -1:
                forms.add("literal")
                assert payload
                continue
            forms.add("rle")
            assert payload[:5] == bytes.fromhex("28b52ffda0")
            assert len(payload) == 13 < declared
            assert struct.unpack_from("<I", payload, 5)[0] == declared
            assert int.from_bytes(payload[9:12], "little") == declared * 8 + 3
            assert zstd["block_types"](payload) == {1}
            runs[ordinal, buffer] = codec.decompress(payload, declared).to_pybytes()
        assert length == (end + 7) // 8 * 8
        assert ipc[start + end:start + length] == bytes(length - end)
    assert events == [(1, False), (0, False), "record", (0, True), "record", (1, True), "record"]
    assert forms == {"empty", "literal", "rle"}
    assert runs == {
        (0, 2): b"z" * 128,
        (2, 6): bytes(128),
        (3, 1): b"\xff" * 128,
        (4, 6): bytes(128),
        (5, 2): b"z" * 64,
        (6, 1): bytes(132),
        (6, 6): bytes(128),
    }


def check_records(ipc):
    fixture = runpy.run_path(str(SCRIPTS / "fixtures.py"))
    schema, _, _ = fixture["mixed_dictionary_values_case"]()
    schema = schema.set(2, pa.field("count", pa.int32(), nullable=False))
    numbers = [-(2**31), None, 2**31 - 1, -7]
    names = ["z" * 64, None, "", "z" * 64]
    extended_numbers = numbers + [-1] * 32
    extended_names = names + ["z" * 64, None, ""]
    snapshots = [{1: numbers, 3: names}, {1: extended_numbers, 3: names},
                 {1: extended_numbers, 3: extended_names}]
    labels = ["α", None, "", "雪"] * 8
    supplied = [
        [labels, [0, 1, None, 2] * 8, [0] * 32, [1, 0, 2, 3] * 8],
        [labels, [4, 35, None, 1] * 8, [0] * 32, [1, 0, 2, 3] * 8],
        [[""] * 32, [4, 35, None, 1] * 8, [0] * 32, [4, 5, 6, 1] * 8],
    ]
    with pa.ipc.open_stream(ipc) as reader:
        assert reader.schema == schema
        batches = list(reader)
    # Check earlier dictionary snapshots after consuming both append frames.
    for batch, columns, dictionaries in zip(batches, supplied, snapshots, strict=True):
        fixture["check_mixed_dictionary_batch"](batch, columns, dictionaries)
    assert batches[0][1].indices.to_pylist()[:3] == [0, 1, None]
    assert batches[0][1].to_pylist()[:3] == [-(2**31), None, None]
    assert not schema[3].nullable and batches[0][3].null_count == 0
    assert batches[0][3][0].as_py() is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    ipc = args.fixture.read_bytes()
    assert hashlib.sha256(ipc).hexdigest() == SHA256
    check_buffers(ipc)
    check_records(ipc)
    print(f"PyArrow 26.0.1 read both typed appends and three records, with verified RLE ({SHA256})")


if __name__ == "__main__":
    main()
