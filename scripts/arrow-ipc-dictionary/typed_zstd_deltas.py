"""Reproduce genuine PyArrow 26.0.1 typed dictionary appends with BUFFER/ZSTD."""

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
    "mixed-dictionary-value-deltas-zstd.arrows": "87f51d382c9fe8cc2145b4939727afe93ba50f78cece37012fa41a32d5aeaec2",
    "mixed-dictionary-value-deltas-zstd-reference.arrows": "ebf2e170bcab2576e99fbc07e405dd69bff617c40adfbb0bd1a3fe57a4946f9f",
}


def case():
    schema, _, _ = FIXTURE["mixed_dictionary_values_case"]()
    base = {1: [-(2**31), None], 3: ["é", None]}
    numeric = {1: base[1] + [2**31 - 1, None, -7, 7] * 16, 3: base[3]}
    final = {1: numeric[1], 3: base[3] + ["", "雪" * 32, None, "repeat"] * 8}
    snapshots = [base, numeric, final]
    supplied = [
        [["α", "", None, "雪" * 8], [0, 1, None, 0], [-1, None, 1, 17], [1, 0, 1, 0]],
        [[None, "β", "", "雪" * 8], [2, 3, None, 65], [-2, 7, None, 3], [0, 1, 0, 1]],
        [["δ", None, "", "雪" * 8], [4, None, 2, 3], [9, 0, -1, None], [3, 2, 1, 33]],
    ]
    return schema, snapshots, [[values * 32 for values in batch] for batch in supplied]


def generate():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    schema, snapshots, supplied = case()
    return [
        FIXTURE["write_mixed_dictionary_snapshots"](
            pa.ipc.new_stream, schema, zip(snapshots, supplied, strict=True), deltas=True, compression=codec
        )
        for codec in ("zstd", None)
    ]


def compare_batches(*streams):
    schema, snapshots, supplied = case()
    assert not schema[3].nullable
    for source in streams:
        with pa.ipc.open_stream(source) as reader:
            assert reader.schema == schema
            batches = list(reader)
        # Read earlier snapshots after consuming all later append frames.
        for batch, values, dictionaries in zip(batches, supplied, snapshots, strict=True):
            FIXTURE["check_mixed_dictionary_batch"](batch, values, dictionaries)
        first = batches[0]
        assert first[1].indices.to_pylist()[:3] == [0, 1, None]
        assert first[1].to_pylist()[:3] == [-(2**31), None, None]
        assert first[3].null_count == 0 and first[3][0].as_py() is None


def compare_buffers(compressed, plain, describe=False):
    codec = pa.Codec("zstd")
    events = []
    actual = list(ZSTD["frames"](compressed, deltas=True))
    reference = list(ZSTD["frames"](plain, deltas=True, compressed=False))
    actual_blocks = set()
    for ordinal, (coded, raw) in enumerate(zip(actual, reference, strict=True)):
        kind, offset, start, size, vector, descriptors = coded
        assert kind == raw[0]
        identity = "record"
        if kind == 2:
            metadata = compressed[offset + 8:start]
            identity = FIXTURE["dictionary_header"](metadata)
            assert identity == FIXTURE["dictionary_header"](plain[raw[1] + 8:raw[2]])
        events.append(identity)
        for (position, extent), (raw_pos, raw_extent) in zip(descriptors, raw[-1], strict=True):
            expected = plain[raw[2] + raw_pos:raw[2] + raw_pos + raw_extent]
            if extent == 0:
                assert not expected
                continue
            physical = start + position
            declared = struct.unpack_from("<q", compressed, physical)[0]
            payload = compressed[physical + 8:physical + extent]
            if declared == -1:
                assert payload == expected
                continue
            assert declared == len(expected)
            assert codec.decompress(payload, declared).to_pybytes() == expected
            if 2 in ZSTD["block_types"](payload):
                actual_blocks.add(ordinal)
        if describe:
            print(ordinal, identity, offset, start, size, offset + 8 + vector, descriptors,
                  "logical", [extent for _, extent in raw[-1]])
    assert events == [(0, False), (1, False), "record", (0, True), "record", (1, True), "record"]
    assert {2, 3, 4, 5, 6} <= actual_blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    streams = generate()
    for (name, digest), source in zip(PINS.items(), streams, strict=True):
        assert source == (HERE / name).read_bytes()
        assert hashlib.sha256(source).hexdigest() == digest
        print(f"{name} SHA-256 {digest}")
    compare_buffers(*streams, describe=args.describe)
    compare_batches(*streams)
    print("PyArrow 26.0.1 reproduced and read both typed ZSTD appends, all records and both null routes")


if __name__ == "__main__":
    main()
