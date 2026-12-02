"""Reproduce and independently read PyArrow 26.0.1 typed BUFFER/LZ4_FRAME append files."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
ORACLE = runpy.run_path(str(SCRIPTS / "typed_zstd_delta_file.py"))
PINS = {
    "file-mixed-dictionary-value-deltas-lz4.arrow": "54ef3a08b38062ba2f8cb1986fd7d1b60683415d70fa257389f5e7f705e947c4",
    "file-mixed-dictionary-value-deltas-zstd-reference.arrow": "4946a6ee8c287da96c4a0904da02f52790685fbe257d256c470cdad6e5879980",
    "file-mixed-dictionary-value-deltas-lz4-reordered.arrow": "f5a941051f0c7d84becaf77c47a45c9d7e1ec00748980435acead351d40d688c",
}


def compressed_block(payload):
    assert payload[:6] == bytes.fromhex("04224d186040")  # Independent 64 KiB blocks.
    block = struct.unpack_from("<I", payload, 7)[0]
    assert block and 11 + (block & 0x7fff_ffff) + 4 == len(payload)
    assert payload[-4:] == bytes(4)
    return block < 2**31  # A clear high bit identifies an actual compressed block.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    schema, snapshots, supplied, alternate = ORACLE["case"]()
    compressed, plain, relocated = ORACLE["generate"](schema, snapshots, supplied, "lz4")
    for (name, pin), source in zip(PINS.items(), (compressed, plain, relocated), strict=True):
        digest = hashlib.sha256(source).hexdigest()
        path = ORACLE["FIXTURE"]["HERE"] / name
        if args.regenerate and not name.endswith("-reference.arrow"):
            path.write_bytes(source)
        else:
            assert path.read_bytes() == source and digest == pin, name
        print(f"{name} SHA-256 {digest}")

    ORACLE["check_buffers"](compressed, plain, args.describe, codec_name="lz4",
                            compression_type=0, compressed_block=compressed_block)
    rows = ORACLE["check_rows"]
    rows(compressed, schema, supplied, snapshots[-1], range(4), range(5))
    rows(plain, schema, supplied, snapshots[-1], range(4), range(5))
    # The third pin is a labeled reordering of intact producer frames and footer descriptors.
    rows(relocated, schema, supplied, alternate, ORACLE["RECORD_ORDER"], ORACLE["DICTIONARY_ORDER"])
    print("PyArrow 26.0.1 verified genuine LZ4 append and record blocks, final dictionaries and the relocation")


if __name__ == "__main__":
    main()
