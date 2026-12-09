"""Reproduce genuine PyArrow 26.0.1 typed dictionary appends with BUFFER/LZ4_FRAME."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
ORACLE = runpy.run_path(str(SCRIPTS / "typed_zstd_deltas.py"))
FIXTURE = ORACLE["FIXTURE"]
FRAMES = ORACLE["ZSTD"]["frames"]
HERE = FIXTURE["HERE"]
PINS = {
    "mixed-dictionary-value-deltas-lz4.arrows": "2ec33c5e2ca686423fd875a829a9403e2fcf293e26fee248d53141a457fd8939",
    "mixed-dictionary-value-deltas-lz4-reference.arrows": "f5e7e8ce998cae38551b82a27152191b8e7dcfc3ea40c5208a38e7402e049502",
}


def case():
    schema, snapshots, supplied = ORACLE["case"]()
    return schema, snapshots + [snapshots[-1]], supplied + [[[], [], [], []]]


def generate(schema, snapshots, supplied):
    return [
        FIXTURE["write_mixed_dictionary_snapshots"](
            pa.ipc.new_stream, schema, zip(snapshots, supplied, strict=True), deltas=True, compression=codec
        )
        for codec in ("lz4", None)
    ]


def inspect_buffers(coded, plain, describe):
    codec = pa.Codec("lz4")
    events, compressed, forms = [], set(), set()
    actual = FRAMES(coded, deltas=True, compression_type=0)
    reference = FRAMES(plain, deltas=True, compressed=False)
    for ordinal, (wire, raw) in enumerate(zip(actual, reference, strict=True)):
        kind, offset, start, size, vector, descriptors = wire
        assert kind == raw[0]
        identity = "record"
        if kind == 2:
            identity = FIXTURE["dictionary_header"](coded[offset + 8:start])
            assert identity == FIXTURE["dictionary_header"](plain[raw[1] + 8:raw[2]])
        events.append(identity)
        for (position, extent), (raw_position, raw_extent) in zip(descriptors, raw[-1], strict=True):
            expected = plain[raw[2] + raw_position:raw[2] + raw_position + raw_extent]
            if extent == 0:
                assert not expected
                forms.add("empty")
                continue
            physical = start + position
            declared = struct.unpack_from("<q", coded, physical)[0]
            payload = coded[physical + 8:physical + extent]
            if declared == -1:
                assert payload == expected
                forms.add("literal")
                continue
            assert declared == len(expected)
            assert payload[:4] == bytes.fromhex("04224d18")
            assert payload[4:6] == b"\x60\x40"  # Independent 64 KiB blocks, no optional flags.
            block = struct.unpack_from("<I", payload, 7)[0]
            assert block != 0 and 11 + (block & 0x7fff_ffff) + 4 == len(payload)
            assert payload[-4:] == bytes(4)
            if block < 2**31:
                compressed.add(ordinal)
                forms.add("compressed")
            else:
                forms.add("stored")
            assert codec.decompress(payload, declared).to_pybytes() == expected
        if describe:
            print(ordinal, identity, offset, start, size, offset + 8 + vector, descriptors,
                  "logical", [extent for _, extent in raw[-1]])
    return events, compressed, forms


def compare_buffers(coded, plain, describe):
    events, compressed, forms = inspect_buffers(coded, plain, describe)
    assert events == [(0, False), (1, False), "record", (0, True), "record", (1, True), "record", "record"]
    assert compressed == {2, 3, 4, 5, 6}
    return forms


def compare_batches(schema, snapshots, supplied, *streams):
    for source in streams:
        with pa.ipc.open_stream(source) as reader:
            assert reader.schema == schema
            batches = list(reader)
        for batch, slots, dictionaries in zip(batches, supplied, snapshots, strict=True):
            FIXTURE["check_mixed_dictionary_batch"](batch, slots, dictionaries)
        first = batches[0]
        assert first[1].indices.to_pylist()[:3] == [0, 1, None]
        assert first[1].to_pylist()[:3] == [-(2**31), None, None]
        assert not schema[3].nullable and first[3].null_count == 0 and first[3][0].as_py() is None


def literal_control(coded, plain):
    """Rewrite the Int32 delta bitmap as an Arrow literal in the same physical frame."""
    control = bytearray(coded)
    wire = list(FRAMES(coded, deltas=True, compression_type=0))[3]
    raw = list(FRAMES(plain, deltas=True, compressed=False))[3]
    assert wire[-1][0][0] == raw[-1][0][0] == 0
    copy_literal = runpy.run_path(str(SCRIPTS / "typed_lz4.py"))["literal"]
    copy_literal(control, plain, wire[1] + 8 + wire[4] + 12, wire[2], raw[2], raw[-1][0][1])
    return control


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    schema, snapshots, supplied = case()
    coded, plain = generate(schema, snapshots, supplied)
    for (name, pin), source in zip(PINS.items(), (coded, plain), strict=True):
        path = HERE / name
        digest = hashlib.sha256(source).hexdigest()
        if args.regenerate:
            path.write_bytes(source)
        else:
            assert source == path.read_bytes() and digest == pin, name
        print(f"{name} SHA-256 {digest}")
    assert compare_buffers(coded, plain, args.describe) == {"empty", "stored", "compressed"}
    literal = literal_control(coded, plain)
    assert compare_buffers(literal, plain, False) == {"empty", "stored", "compressed", "literal"}
    compare_batches(schema, snapshots, supplied, coded, plain, literal)
    print("PyArrow 26.0.1 verified both genuine LZ4 appends, original slots and the labeled literal control")


if __name__ == "__main__":
    main()
