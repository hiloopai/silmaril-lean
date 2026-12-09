"""Independently reproduce and read the pinned typed LZ4 IPC files with PyArrow."""
import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

HERE = Path(__file__).resolve().parents[2] / "tests/formats/arrow-ipc"
STREAM = runpy.run_path(str(HERE / "lz4-frame" / "fixture.py"))
PINS = {
    "file-mixed-dictionary-values-lz4.arrow": "756a387cda048ab4bacf73213085f32641a286c00a1e4bdbf5a783eb6ebba700",
    "file-mixed-dictionary-values-lz4-reference.arrow": "52ef66ea4e38d861ad5a3c3092f33f12deef51ccde005b11ee8b9535d8b70294",
}


def generate(compression="lz4"):
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    with pa.ipc.open_stream((HERE / "lz4-frame" / "mixed-values-plain.arrows").read_bytes()) as source:
        schema = source.schema
        first, empty = list(source)
    batches = [first, first.slice(1, 16), empty]
    files = []
    for codec in (compression, None):
        sink = pa.BufferOutputStream()
        options = pa.ipc.IpcWriteOptions(
            metadata_version=pa.ipc.MetadataVersion.V5, compression=codec, use_threads=False
        )
        with pa.ipc.new_file(sink, schema, options=options) as writer:
            for batch in batches:
                writer.write_batch(batch)
        data = sink.getvalue().to_pybytes()
        reader = pa.ipc.open_file(data)
        assert reader.schema == schema
        assert reader.num_record_batches == len(batches)
        for index, expected in enumerate(batches):
            actual = reader.get_batch(index)
            assert actual.equals(expected)
            for left, right in zip(actual.columns, expected.columns, strict=True):
                if pa.types.is_dictionary(left.type):
                    assert left.indices.equals(right.indices)
                    assert left.dictionary.equals(right.dictionary)
        files.append(data)
    return files


def footer_layout(data):
    assert data[:8] == b"ARROW1\x00\x00"
    assert data[-6:] == b"ARROW1"
    length = struct.unpack_from("<I", data, len(data) - 10)[0]
    footer_start = len(data) - 10 - length
    footer = data[footer_start:-10]
    root = STREAM["target"](footer, 0)
    schema = STREAM["table"](footer, root, 1)
    assert STREAM["table"](footer, schema, 3) is None  # Footer Schema.features is absent too.
    descriptors = []
    for slot in (2, 3):
        vector = STREAM["table"](footer, root, slot)
        count = struct.unpack_from("<I", footer, vector)[0]
        descriptors.append(
            [(footer_start + vector + 4 + 24 * i,
              struct.unpack_from("<qi4xq", footer, vector + 4 + 24 * i))
             for i in range(count)]
        )
    assert [len(vector) for vector in descriptors] == [2, 3]
    return footer_start, descriptors


def layout(data, compressed):
    footer_start, descriptors = footer_layout(data)
    frames = list(STREAM["frames"](data[8:footer_start], compressed))
    assert [kind for kind, _ in frames] == [2, 2, 3, 3, 3]
    for (_, frame), (_, (start, metadata, body)) in zip(frames, sum(descriptors, []), strict=True):
        assert frame["start"] == start + metadata - 8
        assert frame["length"] == body
    return footer_start, descriptors, frames


def check_buffers(compressed, plain):
    codec = pa.Codec("lz4")
    _, _, compressed_frames = layout(compressed, True)
    _, _, plain_frames = layout(plain, False)
    compressed_kinds = set()
    for (kind, physical), (_, logical) in zip(compressed_frames, plain_frames, strict=True):
        for wire, raw in zip(physical["wires"], logical["wires"], strict=True):
            first = 8 + physical["start"] + wire["offset"]
            plain_first = 8 + logical["start"] + raw["offset"]
            expected = plain[plain_first : plain_first + raw["length"]]
            if wire["length"] == 0:
                assert not expected
                continue
            size = struct.unpack_from("<q", compressed, first)[0]
            frame = compressed[first + 8 : first + wire["length"]]
            if size == -1:
                assert frame == expected
            else:
                assert size == len(expected)
                assert frame[:4] == bytes.fromhex("04224d18") and frame[4] & 0x20
                first_block = 7 + (8 if frame[4] & 0x08 else 0)
                if 0 < struct.unpack_from("<I", frame, first_block)[0] < 2**31:
                    compressed_kinds.add(kind)
                assert codec.decompress(frame, size).to_pybytes() == expected
    assert compressed_kinds == {2, 3}


def relocate(data):
    """Move the last record before the bases and swap the first two footer records."""
    footer, (dictionaries, records) = footer_layout(data)
    schema_end = dictionaries[0][1][0]
    result = bytearray(data[:schema_end])
    locations = {}
    for _, (start, metadata, body) in [records[2], *dictionaries, *records[:2]]:
        locations[start] = len(result)
        result += data[start : start + metadata + body]
    assert len(result) == footer - 8
    result += data[footer - 8 :]
    for (word, _), (_, (start, metadata, body)) in zip(
        dictionaries + records, dictionaries + [records[1], records[0], records[2]], strict=True
    ):
        struct.pack_into("<qi4xq", result, word, locations[start], metadata, body)
    return bytes(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--describe", action="store_true")
    parser.add_argument("--write-relocated", type=Path)
    args = parser.parse_args()
    files = generate()
    for (name, sha256), data in zip(PINS.items(), files, strict=True):
        assert data == (HERE / "dictionary" / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == sha256
        print(f"{name} SHA-256 {sha256}")
    check_buffers(*files)
    moved = relocate(files[0])
    moved_reader, reference = pa.ipc.open_file(moved), pa.ipc.open_file(files[1])
    assert moved_reader.schema == reference.schema
    for target, original in enumerate((1, 0, 2)):
        assert moved_reader.get_batch(target).equals(reference.get_batch(original))
    if args.write_relocated:
        args.write_relocated.write_bytes(moved)
    if args.describe:
        for index, data in enumerate(files):
            footer, descriptors, frames = layout(data, index == 0)
            print(f"Footer starts at {footer}")
            for (kind, frame), (word, block) in zip(frames, sum(descriptors, []), strict=True):
                print(kind, word, block, frame)
    print("PyArrow 26.0.1 verified compressed buffers and the labeled relocation against the typed plain file")


if __name__ == "__main__":
    main()
