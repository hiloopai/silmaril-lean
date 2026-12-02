"""Check the Lean-emitted typed BUFFER/LZ4_FRAME append stream with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
PINS = {
    "typed-lz4-delta-stream-writer.arrows": "bedab2ce4f1fe0c9476c4b550daaa5f2f0a08637c3dc60fe87c74dad1a0468f3",
    "typed-lz4-delta-stream-writer-plain.arrows": "ef659735221e3224dc18d4ac91c73a9ac10c6a7b3e08511f6bbfbc5c52a2bd16",
}


def inspect_buffers(coded, plain, *, feature=2, plain_feature=None):
    frames = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))["frames"]
    dictionary_header = runpy.run_path(str(SCRIPTS / "fixtures.py"))["dictionary_header"]
    codec = pa.Codec("lz4")
    events, forms, runs = [], set(), {}
    physical = frames(coded, feature=feature, deltas=True, compression_type=0)
    logical = frames(plain, feature=plain_feature, deltas=True, compressed=False)
    for ordinal, (wire, raw) in enumerate(zip(physical, logical, strict=True)):
        kind, offset, start, length, _, descriptors = wire
        assert kind == raw[0]
        event = "record"
        if kind == 2:
            event = dictionary_header(coded[offset + 8:start])
            assert event == dictionary_header(plain[raw[1] + 8:raw[2]])
        events.append(event)
        end = 0
        for buffer, ((position, extent), (raw_offset, raw_extent)) in enumerate(zip(descriptors, raw[-1], strict=True)):
            assert position == (end + 7) // 8 * 8 and position + extent <= length
            assert coded[start + end:start + position] == bytes(position - end)
            end = position + extent
            expected = plain[raw[2] + raw_offset:raw[2] + raw_offset + raw_extent]
            if extent == 0:
                assert not expected
                forms.add("empty")
                continue
            declared = struct.unpack_from("<q", coded, start + position)[0]
            payload = coded[start + position + 8:start + end]
            if declared == -1:
                assert payload == expected and payload
                forms.add("literal")
                continue
            assert declared == len(expected) and payload[:6] == bytes.fromhex("04224d186040")
            block_size = struct.unpack_from("<I", payload, 7)[0]
            # A nonzero block word with its high bit clear is compressed.
            assert 0 < block_size < 2**31 and len(payload) == 11 + block_size + 4
            assert payload[-4:] == bytes(4)
            forms.add("compressed")
            expanded = codec.decompress(payload, declared).to_pybytes()
            assert expanded == expected
            runs[ordinal, buffer] = expanded
        assert length == (end + 7) // 8 * 8
        assert coded[start + end:start + length] == bytes(length - end)
    return events, forms, runs


def check_buffers(coded, plain):
    events, forms, runs = inspect_buffers(coded, plain)
    assert events == [(1, False), (0, False), "record", (0, True), "record", (1, True), "record"]
    assert forms == {"empty", "literal", "compressed"}
    assert runs == {
        (0, 2): b"z" * 128,
        (2, 6): bytes(128),
        (3, 1): b"\xff" * 128,
        (4, 6): bytes(128),
        (5, 2): b"z" * 64,
        (6, 1): bytes(132),
        (6, 6): bytes(128),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture_directory", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    streams = []
    for name, pin in PINS.items():
        data = (args.fixture_directory / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == pin, name
        streams.append(data)
    check_buffers(*streams)
    check_records = runpy.run_path(str(SCRIPTS / "typed_zstd_delta_stream_writer.py"))["check_records"]
    for data in streams:
        check_records(data)
    print("PyArrow 26.0.1 verified actual LZ4 blocks in both typed appends and three records, and matched plain output")


if __name__ == "__main__":
    main()
