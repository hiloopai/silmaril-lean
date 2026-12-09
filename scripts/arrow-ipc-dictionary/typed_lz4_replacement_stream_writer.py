"""Verify Lean-emitted typed BUFFER/LZ4_FRAME replacements with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
LZ4 = runpy.run_path(str(SCRIPTS / "typed_lz4_delta_stream_writer.py"))
REPLACEMENT = runpy.run_path(str(SCRIPTS / "typed_zstd_replacement_stream_writer.py"))
PINS = {
    "typed-lz4-replacement-stream-writer.arrows": "2ba3c0b26a284e24e7493d8561a6bc9dc15b7c4ff935e6fee4670357ff0eabb5",
    "typed-lz4-replacement-stream-writer-plain.arrows":
        REPLACEMENT["PINS"]["typed-zstd-replacement-stream-writer-plain.arrows"],
}


def check_buffers(coded, plain):
    events, forms, runs = LZ4["inspect_buffers"](coded, plain, feature=(1, 2), plain_feature=1)
    assert events == [
        (1, False), (0, False), "record", (0, True), "record", (0, False), "record", (1, False), "record",
    ]
    assert forms == {"empty", "literal", "compressed"}
    assert runs == {
        (0, 2): b"z" * 128,
        (2, 6): bytes(128),
        (3, 1): b"\xff" * 128,
        (4, 6): bytes(128),
        (5, 1): b"\xff" * 128,
        (6, 6): bytes(128),
        (7, 2): b"q" * 64,
        (8, 1): bytes(132),
        (8, 6): bytes(128),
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
    REPLACEMENT["check_records"](*streams)
    print("PyArrow 26.0.1 verified actual LZ4 blocks in both typed replacements and all four records")


if __name__ == "__main__":
    main()
