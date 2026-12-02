"""Check Lean-emitted typed V5 BUFFER/ZSTD files with appends using PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FILE = runpy.run_path(str(SCRIPTS / "typed_lz4_file_writer.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
FIXTURE = runpy.run_path(str(SCRIPTS / "fixtures.py"))
PINS = {
    "typed-zstd-delta-file-writer.arrow": "4796804b2b876dbc8349a749d72257a5052134606bc67cf1cc27f4bec1626ac7",
    "typed-zstd-delta-file-writer-plain.arrow": "ad1c4ca1d40c73b9058178bb34ad40ed51ab30f73033ef0113306ce861799a76",
}


def frames(data, compressed):
    for kind, offset, start, length, _, descriptors in ZSTD["frames"](
        data, deltas=True, compressed=compressed
    ):
        yield kind, {
            "start": start,
            "length": length,
            "update": FIXTURE["dictionary_header"](data[offset + 8:start]) if kind == 2 else None,
            "wires": [{"offset": pos, "length": extent} for pos, extent in descriptors],
        }


def check_buffers(compressed, plain):
    coded = FILE["layout"](compressed, True, parse_frames=frames, counts=(5, 3))
    raw = FILE["layout"](plain, False, parse_frames=frames, counts=(5, 3))
    expected_updates = [(0, False), (1, False), (0, True), (1, True), (0, True)]
    assert [frame["update"] for _, frame in coded] == expected_updates + [None] * 3
    codec = pa.Codec("zstd")
    forms, runs = set(), {}
    for n, ((kind, physical), (other, logical)) in enumerate(zip(coded, raw, strict=True)):
        assert kind == other and physical["update"] == logical["update"]
        for i, (wire, original) in enumerate(zip(physical["wires"], logical["wires"], strict=True)):
            start = physical["start"] + wire["offset"]
            first = logical["start"] + original["offset"]
            expected = plain[first:first + original["length"]]
            if not wire["length"]:
                forms.add("empty")
                assert not expected
                continue
            declared = struct.unpack_from("<q", compressed, start)[0]
            payload = compressed[start + 8:start + wire["length"]]
            if declared == -1:
                forms.add("literal")
                assert payload == expected
                continue
            forms.add("rle")
            assert declared == len(expected) and len(payload) == 13 < declared
            assert payload[:5] == bytes.fromhex("28b52ffda0")
            assert struct.unpack_from("<I", payload, 5)[0] == declared
            assert int.from_bytes(payload[9:12], "little") == declared * 8 + 3
            assert ZSTD["block_types"](payload) == {1}
            expanded = codec.decompress(payload, declared).to_pybytes()
            assert expanded == expected
            runs[n, i] = expanded
    assert forms == {"empty", "literal", "rle"}
    assert runs == {
        (2, 1): b"\xff" * 128,
        (3, 2): b"z" * 64,
        (5, 6): bytes(128),
        (6, 6): bytes(128),
    }


def check_batches(*files):
    schema, _, _ = FIXTURE["mixed_dictionary_values_case"]()
    schema = schema.set(2, pa.field("count", pa.int32(), nullable=False))
    text = "z" * 64
    dictionaries = {
        1: [-(2**31), None, 2**31 - 1, -7] + [-1] * 32 + [17, None],
        3: ["α", None, text, None, ""],
    }
    supplied = [
        [["雪", None, "", "é"] * 8, [36, 35, None, 1] * 8, [0] * 32, [2, 3, 4, 1] * 8],
        [["", "雪", None, "α"] * 8, [0, 1, None, 2] * 8, [0] * 32, [1, 0, 2, 3] * 8],
        [[], [], [], []],
    ]
    expected_columns = []
    for position in range(len(schema)):
        cells = [value for batch in supplied for value in batch[position]]
        if position in dictionaries:
            cells = [None if slot is None else dictionaries[position][slot] for slot in cells]
        expected_columns.append(cells)
    for data in files:
        with pa.ipc.open_file(data) as reader:
            assert reader.schema == schema and reader.num_record_batches == 3
            for ordinal in (2, 0, 1):
                FIXTURE["check_mixed_dictionary_batch"](reader.get_batch(ordinal), supplied[ordinal], dictionaries)
            first = reader.get_batch(0)
            assert first[1].indices.to_pylist()[:4] == [36, 35, None, 1]
            assert first[1].to_pylist()[:4] == [17, -1, None, None]
            assert not schema[3].nullable and first[3].null_count == 0
            assert first[3].indices[1].as_py() == 3 and first[3][1].as_py() is None
            assert [column.to_pylist() for column in reader.read_all().columns] == expected_columns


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
    check_batches(*files)
    print("PyArrow 26.0.1 verified exact typed append and record RLE, final dictionaries and matching plain file")


if __name__ == "__main__":
    main()
