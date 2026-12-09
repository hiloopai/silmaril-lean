"""Read Lean's typed BUFFER/ZSTD file with PyArrow 26.0.1 and compare it to the plain file."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
FILE = runpy.run_path(str(SCRIPTS / "typed_lz4_file_writer.py"))
ZSTD = runpy.run_path(str(SCRIPTS / "typed_zstd.py"))
PINS = {
    "typed-zstd-file-writer.arrow": "0ec8099c007b7eedc6087179e28ddf6a722ca89cc70908bc98a15e70f47bb5dd",
    "typed-lz4-file-writer-plain.arrow": FILE["PINS"]["typed-lz4-file-writer-plain.arrow"],
}


def zstd_frames(data, compressed):
    assert compressed
    for kind, _, start, length, _, descriptors in ZSTD["frames"](data):
        yield kind, {
            "start": start,
            "length": length,
            "wires": [{"offset": offset, "length": extent} for offset, extent in descriptors],
        }


def check_buffers(compressed, plain):
    frames = FILE["layout"](compressed, True, parse_frames=zstd_frames)
    reference = FILE["layout"](plain, False)
    assert [frame["length"] for _, frame in frames] == [40, 72, 392, 16]
    codec = pa.Codec("zstd")
    forms = set()
    runs = {}
    for frame, ((kind, coded), (other, raw)) in enumerate(zip(frames, reference, strict=True)):
        assert kind == other
        for ordinal, (wire, logical) in enumerate(zip(coded["wires"], raw["wires"], strict=True)):
            start = coded["start"] + wire["offset"]
            first = raw["start"] + logical["offset"]
            expected = plain[first:first + logical["length"]]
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
            runs[frame, ordinal] = expanded
    assert forms == {"empty", "literal", "rle"}
    assert runs == {(1, 2): b"z" * 128, (2, 6): bytes(128)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture_directory", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    files = []
    for name, digest in PINS.items():
        data = (args.fixture_directory / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest
        files.append(data)
    check_buffers(*files)
    FILE["check_batches"](*files)
    print("PyArrow 26.0.1 verified both schemas, exact footer extents and base and record ZSTD RLE")


if __name__ == "__main__":
    main()
