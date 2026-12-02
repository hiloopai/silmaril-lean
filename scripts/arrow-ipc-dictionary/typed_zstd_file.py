"""Reproduce the typed BUFFER/ZSTD V5 file and independently check its readback."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FILE = runpy.run_path(str(SCRIPTS / "typed_lz4_file.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
FIXTURES = FILE["HERE"] / "dictionary"
PINS = {
    "file-mixed-dictionary-values-zstd.arrow": "3f1cd865bb4afbb70d19ff8b5e003c3be6e2f5b956182655ad07fe3cf8801ef5",
    "file-mixed-dictionary-values-lz4-reference.arrow": FILE["PINS"]["file-mixed-dictionary-values-lz4-reference.arrow"],
}


def compare_buffers(compressed, plain, describe):
    footer, descriptors = FILE["footer_layout"](compressed)
    plain_footer, _ = FILE["footer_layout"](plain)
    frames = list(ZSTD["frames"](compressed[8:footer]))
    reference = list(FILE["STREAM"]["frames"](plain[8:plain_footer], compressed=False))
    assert [kind for kind, *_ in frames] == [2, 2, 3, 3, 3]
    real_compression = set()
    empty = set()
    codec = pa.Codec("zstd")
    for wire, raw, (_, block) in zip(frames, reference, sum(descriptors, []), strict=True):
        kind, offset, start, length, vector, buffers = wire
        assert (offset + 8, start - offset, length) == block
        assert kind == raw[0]
        if describe:
            print("Frame", kind, block, "descriptor vector", offset + 16 + vector, "buffers", buffers)
        for (position, size), source in zip(buffers, raw[1]["wires"], strict=True):
            logical = 8 + raw[1]["start"] + source["offset"]
            expected = plain[logical:logical + source["length"]]
            if size == 0:
                assert not expected
                empty.add(kind)
                continue
            physical = 8 + start + position
            declared = struct.unpack_from("<q", compressed, physical)[0]
            payload = compressed[physical + 8:physical + size]
            if declared == -1:
                assert payload == expected
            else:
                assert declared == len(expected)
                if 2 in ZSTD["block_types"](payload):
                    real_compression.add(kind)
                assert codec.decompress(payload, declared).to_pybytes() == expected
    assert real_compression == {2, 3} and 3 in empty
    if describe:
        print("Footer", footer, descriptors)


def compare_batches(compressed, plain, order):
    actual, reference = pa.ipc.open_file(compressed), pa.ipc.open_file(plain)
    assert actual.schema == reference.schema
    assert actual.num_record_batches == reference.num_record_batches == len(order)
    for ordinal, selected in enumerate(order):
        batch, expected = actual.get_batch(ordinal), reference.get_batch(selected)
        assert batch.equals(expected)
        for column in (1, 3):
            left, right = batch[column], expected[column]
            assert left.indices.equals(right.indices)
            assert left.dictionary.equals(right.dictionary)
            assert left.dictionary_decode().equals(right.dictionary_decode())
    first = reference.get_batch(0)
    assert first[1].indices.to_pylist()[:4] == [0, None, 1, 31]
    assert first[1].dictionary[1].as_py() is None
    assert first[3].null_count == 0
    assert first[3].dictionary.to_pylist()[:3] == [-(2**31), None, 2**31 - 1]


def literal_control(compressed, plain):
    """Retain the footer extents when replacing the first base bitmap with a literal."""
    start, _ = FILE["footer_layout"](compressed)
    plain_start, _ = FILE["footer_layout"](plain)
    ipc = ZSTD["literal_control"](compressed[8:start], plain[8:plain_start])
    return compressed[:8] + ipc + compressed[start:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--describe", action="store_true")
    parser.add_argument("--controls", type=Path)
    args = parser.parse_args()
    compressed, plain = FILE["generate"]("zstd")
    for (name, digest), data in zip(PINS.items(), (compressed, plain), strict=True):
        assert data == (FIXTURES / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest
        print(f"{name} SHA-256 {digest}")
    compare_buffers(compressed, plain, args.describe)
    compare_batches(compressed, plain, (0, 1, 2))
    moved = FILE["relocate"](compressed)
    compare_batches(moved, plain, (1, 0, 2))
    literal = literal_control(compressed, plain)
    compare_buffers(literal, plain, False)
    compare_batches(literal, plain, (0, 1, 2))
    if args.controls:
        args.controls.mkdir(parents=True, exist_ok=True)
        (args.controls / "typed-zstd-file-relocated.arrow").write_bytes(moved)
        (args.controls / "typed-zstd-file-literal.arrow").write_bytes(literal)
    print("PyArrow 26.0.1 verified typed ZSTD file buffers, records and labeled controls")


if __name__ == "__main__":
    main()
