"""Reproduce the linked-header control for the pinned, reordered LZ4 delta file."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
SOURCE = runpy.run_path(str(SCRIPTS / "typed_lz4_delta_file.py"))
ORACLE = SOURCE["ORACLE"]
FIXTURE = ORACLE["FIXTURE"]
XXH32 = runpy.run_path(str(SCRIPTS / "typed_lz4_linked_delta_control.py"))["xxh32"]
NAME = "file-mixed-dictionary-value-deltas-lz4-linked-control.arrow"
PIN = "b3be506947b280e9b2bb9c6fb94fc02d4fa914a9248d82df12a54d0cf9e02a36"


def linked_control(source):
    footer, _, vectors = FIXTURE["file_block_vectors"](source)
    last_offset = max(offset for offset, _, _ in sum(vectors, []))
    output = bytearray(source)
    blocks = work = 0
    linked_kinds = set()
    for kind, offset, start, _, _, buffers in ORACLE["ZSTD"]["frames"](
        source[8:footer], deltas=True, compression_type=0
    ):
        for position, extent in buffers:
            if extent == 0:
                continue
            prefix = start + 8 + position
            declared, = struct.unpack_from("<q", source, prefix)
            header = prefix + 8
            payload = source[header:prefix + extent]
            if declared == -1:
                work += len(payload)
                continue
            SOURCE["compressed_block"](payload)  # Check independent mode and exactly one block.
            blocks += 1
            work += len(payload) + declared + 1
            # Keep the original independent frames in the last physical message.
            if offset + 8 != last_offset:
                output[header + 4] &= ~0x20
                output[header + 6] = (XXH32(output[header + 4:header + 6]) >> 8) & 0xFF
                linked_kinds.add(kind)
    assert linked_kinds == {2, 3}
    return bytes(output), blocks, work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    schema, snapshots, supplied, alternate = ORACLE["case"]()
    _, _, relocated = ORACLE["generate"](schema, snapshots, supplied, "lz4")
    relocated_name = "file-mixed-dictionary-value-deltas-lz4-reordered.arrow"
    assert hashlib.sha256(relocated).hexdigest() == SOURCE["PINS"][relocated_name]
    control, blocks, work = linked_control(relocated)
    ORACLE["check_rows"](control, schema, supplied, alternate, ORACLE["RECORD_ORDER"],
                         ORACLE["DICTIONARY_ORDER"])
    digest = hashlib.sha256(control).hexdigest()
    path = FIXTURE["HERE"] / NAME
    if args.regenerate:
        path.write_bytes(control)
    else:
        assert digest == PIN and control == path.read_bytes()
    print(f"PyArrow 26.0.1 verified the labeled linked-dispatch delta file: {digest}")
    print(f"Counted LZ4 budget: {blocks} blocks, {work} work")


if __name__ == "__main__":
    main()
