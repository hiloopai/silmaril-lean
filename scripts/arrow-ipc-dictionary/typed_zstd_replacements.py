"""Reproduce PyArrow 26.0.1 typed BUFFER/ZSTD replacements and the schema-feature control."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FIXTURE = runpy.run_path(str(SCRIPTS / "fixtures.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
HERE = FIXTURE["HERE"]
PINS = {
    "mixed-dictionary-value-replacements-zstd.arrows": "54fd15cfc60ecdef30c481ad2b9e1a81b63babbc526eee7b951557a1ee9f8dde",
    "mixed-dictionary-value-replacements-zstd-advertised.arrows": "f9939e05d8307a4f4171327406e2b85658d920e2ada8945292fcccabdf26166d",
    "mixed-dictionary-value-replacements-zstd-reference.arrows": "ac09a5b798690778af386abd26986405bde35bcd36309b65d2fab0b065d5e138",
}


def case():
    schema, _, _ = FIXTURE["mixed_dictionary_values_case"]()
    old_ints = [-(2**31), None] + [-7, 7, -1, 17] * 24
    new_ints = [2**31 - 1, None] + [17, -19, 17, 33] * 12
    old_text = ["é", None, "gone"] + ["old雪" * 16] * 10
    new_text = ["雪" * 48, None, ""] + ["newα" * 16] * 4
    snapshots = [
        {1: old_ints, 3: old_text}, {1: new_ints, 3: old_text}, {1: new_ints, 3: new_text},
        {1: new_ints + [-7], 3: new_text}, {1: [], 3: new_text},
    ]
    supplied = [
        [["α", "", None, "old" * 24], [97, 1, None, 0], [-1, None, 0, 1], [1, 12, 0, 1]],
        [[None, "β", "", "雪" * 24], [0, 1, None, 49], [-2, 7, None, 3], [12, 1, 0, 1]],
        [["δ", "", None, "é" * 24], [1, 0, None, 49], [9, 0, -1, None], [0, 1, 6, 1]],
        [["next", None, "", "old" * 24], [50, 1, None, 0], [5, None, 1, -1], [1, 0, 6, 1]],
        [[None, "", "γ", "雪" * 24], [None] * 4, [0, -1, None, 1], [0, 1, 6, 1]],
    ]
    return schema, snapshots, [[values * 32 for values in batch] for batch in supplied]


def generate():
    schema, snapshots, supplied = case()
    coded, plain = [
        FIXTURE["write_mixed_dictionary_snapshots"](
            pa.ipc.new_stream, schema, zip(snapshots, supplied, strict=True), deltas=True, compression=codec
        )
        for codec in ("zstd", None)
    ]
    edited = FIXTURE["advertise_replacement_feature"](coded, (1, 2))
    size, = struct.unpack_from("<I", coded, 4)
    assert coded[:8 + size] == plain[:8 + size]
    assert edited[8 + size + 48:] == coded[8 + size:]
    return coded, edited, plain


def compare_buffers(coded, plain, describe=False):
    codec = pa.Codec("zstd")
    events, compressed = [], set()
    physical = ZSTD["frames"](coded, deltas=True)
    logical = ZSTD["frames"](plain, deltas=True, compressed=False)
    for ordinal, (wire, raw) in enumerate(zip(physical, logical, strict=True)):
        kind, offset, start, length, _, descriptors = wire
        assert kind == raw[0]
        event = "record"
        if kind == 2:
            event = FIXTURE["dictionary_header"](coded[offset + 8:start])
            assert event == FIXTURE["dictionary_header"](plain[raw[1] + 8:raw[2]])
        events.append(event)
        for (position, extent), (raw_pos, raw_extent) in zip(descriptors, raw[-1], strict=True):
            expected = plain[raw[2] + raw_pos:raw[2] + raw_pos + raw_extent]
            if not extent:
                assert not expected
                continue
            begin = start + position
            declared = struct.unpack_from("<q", coded, begin)[0]
            payload = coded[begin + 8:begin + extent]
            if declared == -1:
                assert payload == expected
                continue
            if 2 in ZSTD["block_types"](payload):
                compressed.add(ordinal)
            assert declared == len(expected) and codec.decompress(payload, declared).to_pybytes() == expected
        if describe:
            print(ordinal, event, offset, start, length, descriptors, [extent for _, extent in raw[-1]])
    assert events == [
        (0, False), (1, False), "record", (0, False), "record", (1, False),
        "record", (0, True), "record", (0, False), "record",
    ]
    assert {2, 3, 4, 5, 6, 8, 10} <= compressed, compressed


def compare_batches(*streams):
    schema, snapshots, supplied = case()
    for data in streams:
        with pa.ipc.open_stream(data) as reader:
            assert reader.schema == schema
            batches = list(reader)
        for batch, values, dictionaries in zip(batches, supplied, snapshots, strict=True):
            FIXTURE["check_mixed_dictionary_batch"](batch, values, dictionaries)
        first = batches[0]
        assert first[1].indices.to_pylist()[:4] == [97, 1, None, 0]
        assert first[1].to_pylist()[:4] == [17, None, None, -(2**31)]
        assert not schema[3].nullable and first[3].null_count == 0
        assert first[3].indices[0].as_py() == 1 and first[3][0].as_py() is None


def check_stale_control(coded, edited, *, compression_type=1):
    # Reuse the complete earlier record after the UTF-8 shrink. Its first
    # required name slot is valid in the earlier generation only.
    frames = list(ZSTD["frames"](coded, deltas=True, compression_type=compression_type))
    earlier, shrink_record, following = [frames[i][1] + 48 for i in (4, 6, 7)]
    earlier_end = frames[5][1] + 48
    stale = edited[:shrink_record] + edited[earlier:earlier_end] + edited[following:]
    schema, snapshots, supplied = case()
    with pa.ipc.open_stream(stale) as reader:
        assert reader.schema == schema
        prefix = [reader.read_next_batch(), reader.read_next_batch()]
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 12" in str(error), error
        else:
            raise AssertionError("PyArrow accepted a retired UTF-8 dictionary slot")
    for batch, values, dictionaries in zip(prefix, supplied[:2], snapshots[:2], strict=True):
        FIXTURE["check_mixed_dictionary_batch"](batch, values, dictionaries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    coded, edited, plain = generate()
    metadata_size, = struct.unpack_from("<I", edited, 4)
    metadata = edited[8:8 + metadata_size]
    wire = ZSTD["WIRE"]
    schema = wire["table"](metadata, wire["target"](metadata, 0), 2)
    feature = wire["table"](metadata, schema, 3)
    assert struct.unpack_from("<I2q", metadata, feature) == (2, 1, 2)
    compare_buffers(coded, plain, args.describe)
    compare_batches(coded, edited, plain)
    check_stale_control(coded, edited)
    for (name, pin), data in zip(PINS.items(), (coded, edited, plain), strict=True):
        digest = hashlib.sha256(data).hexdigest()
        if args.regenerate:
            (HERE / name).write_bytes(data)
            print(f"{digest}  {name}")
        else:
            assert data == (HERE / name).read_bytes() and digest == pin, name
    print("PyArrow 26.0.1 verified genuine ZSTD Int32 and UTF-8 replacements, original slots and the schema-only control")


if __name__ == "__main__":
    main()
