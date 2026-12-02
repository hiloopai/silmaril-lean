"""Check Lean-emitted typed V5 BUFFER/LZ4_FRAME files with appends using PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FILE = runpy.run_path(str(SCRIPTS / "typed_lz4_file_writer.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
DELTA_FILE = runpy.run_path(str(SCRIPTS / "typed_zstd_delta_file_writer.py"))
FIXTURE = runpy.run_path(str(SCRIPTS / "fixtures.py"))
PINS = {
    "typed-lz4-delta-file-writer.arrow": "c535ee5547a77b2361f661b3171ac1d18cc0b149fa16d235b1e0d5ba311c5530",
    "typed-lz4-delta-file-writer-plain.arrow": "ad1c4ca1d40c73b9058178bb34ad40ed51ab30f73033ef0113306ce861799a76",
}


def frames(data, compressed):
    for kind, offset, start, length, _, descriptors in ZSTD["frames"](
        data, deltas=True, compressed=compressed, compression_type=0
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

    codec = pa.Codec("lz4")
    forms, runs = set(), {}
    for ordinal, ((kind, physical), (other, logical)) in enumerate(zip(coded, raw, strict=True)):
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
                assert payload == expected and payload
                continue
            forms.add("compressed")
            assert declared == len(expected) and payload[:6] == bytes.fromhex("04224d186040")
            block_size = struct.unpack_from("<I", payload, 7)[0]
            assert 0 < block_size < 2**31  # The stored-block bit is clear.
            assert len(payload) == 11 + block_size + 4 < declared
            assert payload[-4:] == bytes(4)
            expanded = codec.decompress(payload, declared).to_pybytes()
            assert expanded == expected
            runs[ordinal, i] = expanded

    assert forms == {"empty", "literal", "compressed"}
    assert runs == {
        (2, 1): b"\xff" * 128,
        (3, 2): b"z" * 64,
        (5, 6): bytes(128),
        (6, 6): bytes(128),
    }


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
    DELTA_FILE["check_batches"](*files)
    print("PyArrow 26.0.1 verified compressed LZ4 in both typed appends and both nonempty records, matching plain output")


if __name__ == "__main__":
    main()
