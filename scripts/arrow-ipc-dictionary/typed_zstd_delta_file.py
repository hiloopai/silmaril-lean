"""Reproduce PyArrow 26.0.1 typed BUFFER/ZSTD files with dictionary appends."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FIXTURE = runpy.run_path(str(SCRIPTS / "fixtures.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
STREAM = runpy.run_path(str(SCRIPTS / "typed_zstd_deltas.py"))
NAMES = (
    "file-mixed-dictionary-value-deltas-zstd.arrow",
    "file-mixed-dictionary-value-deltas-zstd-reference.arrow",
    "file-mixed-dictionary-value-deltas-zstd-reordered.arrow",
)
PINS = (
    "79d290d06871c839c0806c70e9c1410fc36b0214b307116f0efdbd1b5b24e27b",
    "4946a6ee8c287da96c4a0904da02f52790685fbe257d256c470cdad6e5879980",
    "60140b6f3925b5b5457bbfc86619d165ec7a1d8a93f5812e9fc633b2ece22014",
)
DICTIONARY_ORDER = (1, 0, 4, 3, 2)
RECORD_ORDER = (0, 3, 1, 2)
EVENTS = [(0, False), (1, False), (0, True), (1, True), (0, True)]


def case():
    schema, snapshots, supplied = STREAM["case"]()
    numeric_tail = [11, None, 12, -12] * 12
    final = {1: snapshots[-1][1] + numeric_tail, 3: snapshots[-1][3]}
    alternate = {1: snapshots[0][1] + numeric_tail + snapshots[1][1][2:], 3: final[3]}
    snapshots.append(final)
    supplied.append([["雪", None, "", "β"] * 32, [66, 113, None, 2] * 32,
                     [7, -8, None, 11] * 32, [1, 2, 3, 33] * 32])
    return schema, snapshots, supplied, alternate


def generate(schema, snapshots, supplied, codec_name="zstd"):
    files = [
        FIXTURE["write_mixed_dictionary_snapshots"](
            pa.ipc.new_file, schema, zip(snapshots, supplied, strict=True), deltas=True, compression=codec,
        )
        for codec in (codec_name, None)
    ]
    _, _, (dictionaries, records) = FIXTURE["file_block_vectors"](files[0])
    # Synthetic relocation of intact frames. The first physical record uses
    # appended entries. Reversing the numeric append descriptors changes slots.
    physical = [records[3], dictionaries[4], records[0], dictionaries[1], dictionaries[2],
                records[2], dictionaries[0], dictionaries[3], records[1]]
    files.append(FIXTURE["relocate_file"](
        files[0], physical, [dictionaries[i] for i in DICTIONARY_ORDER], [records[i] for i in RECORD_ORDER],
    ))
    return files


def check_buffers(compressed, plain, describe, *, codec_name="zstd", compression_type=1, compressed_block=None):
    codec = pa.Codec(codec_name)
    if compressed_block is None:
        compressed_block = lambda payload: 2 in ZSTD["block_types"](payload)
    footer, _, vectors = FIXTURE["file_block_vectors"](compressed)
    plain_footer, _, raw_vectors = FIXTURE["file_block_vectors"](plain)
    blocks = sorted(sum(vectors, []))
    raw_blocks = sorted(sum(raw_vectors, []))
    actual = list(ZSTD["frames"](compressed[8:footer], deltas=True, compression_type=compression_type))
    reference = list(ZSTD["frames"](plain[8:plain_footer], deltas=True, compressed=False))
    compressed_updates, compressed_records = [], 0
    for coded, raw, descriptor, raw_descriptor in zip(actual, reference, blocks, raw_blocks, strict=True):
        kind, offset, start, size, vector, buffers = coded
        assert kind == raw[0]
        assert descriptor == (offset + 8, start - offset, size)
        assert raw_descriptor == (raw[1] + 8, raw[2] - raw[1], raw[3])
        update = FIXTURE["dictionary_header"](compressed[offset + 16:start + 8]) if kind == 2 else None
        actual_block = False
        for (position, extent), (raw_pos, raw_extent) in zip(buffers, raw[-1], strict=True):
            expected = plain[raw[2] + 8 + raw_pos:raw[2] + 8 + raw_pos + raw_extent]
            if extent == 0:
                assert not expected
                continue
            physical = start + 8 + position
            declared = struct.unpack_from("<q", compressed, physical)[0]
            payload = compressed[physical + 8:physical + extent]
            if declared == -1:
                assert payload == expected
            else:
                assert declared == len(expected) and codec.decompress(payload, declared).to_pybytes() == expected
                actual_block |= compressed_block(payload)
        if actual_block:
            if update is None:
                compressed_records += 1
            elif update[1]:
                compressed_updates.append(update[0])
        if describe:
            print(update, descriptor, "descriptor vector", offset + 16 + vector, buffers,
                  "logical extents", [extent for _, extent in raw[-1]])
    assert compressed_updates == [0, 1, 0] and compressed_records == 4


def check_rows(source, schema, supplied, dictionaries, order, dictionary_order):
    footer, _, (updates, _) = FIXTURE["file_block_vectors"](source)
    table = FIXTURE["target"](source, footer)
    schema_table = FIXTURE["target"](source, FIXTURE["table_slot"](source, table, 1))
    assert FIXTURE["table_slot"](source, schema_table, 3) is None  # No features vector.
    assert [FIXTURE["dictionary_header"](source[offset + 8:offset + metadata])
            for offset, metadata, _ in updates] == [EVENTS[i] for i in dictionary_order]
    with pa.ipc.open_file(source) as reader:
        assert reader.schema == schema and reader.num_record_batches == len(order)
        for ordinal in reversed(range(len(order))):
            FIXTURE["check_mixed_dictionary_batch"](reader.get_batch(ordinal), supplied[order[ordinal]], dictionaries)
        first = reader.get_batch(0)
        assert first[1].indices.to_pylist()[:3] == [0, 1, None]
        assert first[1].to_pylist()[:3] == [-(2**31), None, None]
        assert not schema[3].nullable and first[3].null_count == 0 and first[3][0].as_py() is None
        expected = []
        for position in range(len(schema)):
            cells = [cell for ordinal in order for cell in supplied[ordinal][position]]
            if position in dictionaries:
                cells = [None if index is None else dictionaries[position][index] for index in cells]
            expected.append(cells)
        assert [column.to_pylist() for column in reader.read_all().columns] == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    schema, snapshots, supplied, alternate = case()
    compressed, plain, relocated = generate(schema, snapshots, supplied)
    for name, pin, source in zip(NAMES, PINS, (compressed, plain, relocated), strict=True):
        digest = hashlib.sha256(source).hexdigest()
        path = FIXTURE["HERE"] / name
        if args.regenerate:
            path.write_bytes(source)
        else:
            assert path.read_bytes() == source and digest == pin, name
        print(f"{name} SHA-256 {digest}")
    check_buffers(compressed, plain, args.describe)
    check_rows(compressed, schema, supplied, snapshots[-1], range(4), range(5))
    check_rows(plain, schema, supplied, snapshots[-1], range(4), range(5))
    check_rows(relocated, schema, supplied, alternate, RECORD_ORDER, DICTIONARY_ORDER)
    print("PyArrow 26.0.1 independently read both typed ZSTD appends, final dictionaries and reordered footer records")


if __name__ == "__main__":
    main()
