"""Replay the pinned LZ4 stream and the labeled literal-sentinel control with PyArrow."""
import argparse
import runpy
import struct
from pathlib import Path

import pyarrow as pa

FIXTURES = Path(__file__).resolve().parents[2] / "tests/formats/arrow-ipc/lz4-frame"


def literal(data, reference, length_word, start, plain_start, count):
    old_length = struct.unpack_from("<Q", data, length_word)[0]
    assert old_length >= count + 8
    struct.pack_into("<Q", data, length_word, count + 8)
    struct.pack_into("<q", data, start, -1)
    data[start + 8 : start + 8 + count] = reference[plain_start : plain_start + count]
    data[start + 8 + count : start + old_length] = bytes(old_length - 8 - count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-control", type=Path)
    args = parser.parse_args()
    oracle = runpy.run_path(str(FIXTURES / "fixture.py"))
    compressed, plain = oracle["generate"]()
    assert compressed == (FIXTURES / "mixed-values-lz4.arrows").read_bytes()
    assert plain == (FIXTURES / "mixed-values-plain.arrows").read_bytes()

    # Rewrite one small bitmap descriptor in a DictionaryBatch and a RecordBatch.
    # All other descriptors, frame extents, and the producer pins are preserved.
    control = bytearray(compressed)
    literal(control, plain, 512, 576, 560, 4)
    literal(control, plain, 1208, 1416, 3656, 16)
    actual, expected = pa.ipc.open_stream(control), pa.ipc.open_stream(plain)
    assert actual.schema == expected.schema
    for got, want in zip(actual, expected, strict=True):
        assert got.equals(want)
        for left, right in zip(got.columns, want.columns, strict=True):
            if pa.types.is_dictionary(left.type):
                assert left.indices.equals(right.indices)
                assert left.dictionary.equals(right.dictionary)
    if args.write_control:
        args.write_control.write_bytes(control)
    print(f"PyArrow {pa.__version__} recovered the typed bases and batches across both literal edits")


if __name__ == "__main__":
    main()
