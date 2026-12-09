"""Verify Lean-emitted typed BUFFER/ZSTD dictionary replacements using PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
FIXTURE = runpy.run_path(str(SCRIPTS / "fixtures.py"))
PINS = {
    "typed-zstd-replacement-stream-writer.arrows": "b0c575c4a909193e8ef71b309ea939d19777ed350cd963ea69b346947d8f07a7",
    "typed-zstd-replacement-stream-writer-plain.arrows": "820fbac47429cc6a5c4ba7ac2c21d80324babc05463a72ae51862e42afb1a467",
}


def check_buffers(coded, plain):
    codec = pa.Codec("zstd")
    physical = ZSTD["frames"](coded, feature=(1, 2), deltas=True)
    logical = ZSTD["frames"](plain, feature=1, deltas=True, compressed=False)
    events, forms, runs = [], set(), {}
    for ordinal, (wire, raw) in enumerate(zip(physical, logical, strict=True)):
        kind, offset, start, length, _, descriptors = wire
        assert kind == raw[0]
        if kind == 2:
            event = FIXTURE["dictionary_header"](coded[offset + 8:start])
            assert event == FIXTURE["dictionary_header"](plain[raw[1] + 8:raw[2]])
        else:
            event = "record"
        events.append(event)
        end = 0
        for buffer, ((pos, extent), (raw_pos, raw_extent)) in enumerate(zip(descriptors, raw[-1], strict=True)):
            assert pos == (end + 7) // 8 * 8 and pos + extent <= length
            assert coded[start + end:start + pos] == bytes(pos - end)
            end = pos + extent
            expected = plain[raw[2] + raw_pos:raw[2] + raw_pos + raw_extent]
            if extent == 0:
                assert not expected
                forms.add("empty")
                continue
            declared = struct.unpack_from("<q", coded, start + pos)[0]
            payload = coded[start + pos + 8:start + end]
            if declared == -1:
                assert payload and payload == expected
                forms.add("literal")
                continue
            forms.add("rle")
            assert declared == len(expected) and len(payload) == 13 < declared
            assert payload[:5] == bytes.fromhex("28b52ffda0")
            assert struct.unpack_from("<I", payload, 5)[0] == declared
            assert int.from_bytes(payload[9:12], "little") == declared * 8 + 3
            assert ZSTD["block_types"](payload) == {1}
            expanded = codec.decompress(payload, declared).to_pybytes()
            assert expanded == expected
            runs[ordinal, buffer] = expanded
        assert length == (end + 7) // 8 * 8
        assert coded[start + end:start + length] == bytes(length - end)
    assert events == [
        (1, False), (0, False), "record", (0, True), "record", (0, False), "record", (1, False), "record",
    ]
    assert forms == {"empty", "literal", "rle"}
    assert runs == {
        (0, 2): b"z" * 128,
        (2, 6): bytes(128),
        (3, 1): b"\xff" * 128,
        (4, 6): bytes(128),
        (5, 1): b"\xff" * 128,
        (6, 6): bytes(128),
        (7, 2): b"q" * 64,
        (8, 1): bytes(132),
        (8, 6): bytes(128),
    }


def check_records(*streams):
    schema, _, _ = FIXTURE["mixed_dictionary_values_case"]()
    schema = schema.set(2, pa.field("count", pa.int32(), nullable=False))
    amounts = [-(2**31), None, 2**31 - 1, -7]
    names = ["z" * 64, None, "", "z" * 64]
    amount_run = [-1] * 32
    snapshots = [
        {1: amounts, 3: names}, {1: amounts + amount_run, 3: names},
        {1: amount_run, 3: names}, {1: amount_run, 3: ["q" * 64, None]},
    ]
    labels, counts, old_names = ["α", None, "", "雪"] * 8, [0] * 32, [1, 0, 2, 3] * 8
    supplied = [
        [labels, [0, 1, None, 2] * 8, counts, old_names],
        [labels, [4, 35, None, 1] * 8, counts, old_names],
        [labels, [0, 31, None, 1] * 8, counts, old_names],
        [[""] * 32, [0, 31, None, 1] * 8, counts, [1, 0, 0, 1] * 8],
    ]
    for data in streams:
        with pa.ipc.open_stream(data) as reader:
            assert reader.schema == schema
            batches = list(reader)
        # Check earlier record snapshots after the later replacements.
        for batch, columns, dictionaries in zip(batches, supplied, snapshots, strict=True):
            FIXTURE["check_mixed_dictionary_batch"](batch, columns, dictionaries)
        first = batches[0]
        assert first[1].indices.to_pylist()[:3] == [0, 1, None]
        assert first[1].to_pylist()[:3] == [-(2**31), None, None]
        assert not schema[3].nullable and first[3].null_count == 0
        assert first[3].indices[0].as_py() == 1 and first[3][0].as_py() is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture_directory", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    files = []
    for name, digest in PINS.items():
        data = (args.fixture_directory / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, name
        files.append(data)
    check_buffers(*files)
    check_records(*files)
    print("PyArrow 26.0.1 verified genuine ZSTD RLE replacements and records against the uncompressed stream")


if __name__ == "__main__":
    main()
