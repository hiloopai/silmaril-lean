"""Verify pinned IPC bytes, or independently reproduce them with PyArrow 26.0.1."""
import argparse
import hashlib
import json
import struct
from pathlib import Path

HERE = Path(__file__).resolve().parent


def generate():
    import pyarrow as pa

    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    string_base = pa.array(["雪" * 32, None, ""] + ["é" * 32] * 29, pa.string())
    int_base = pa.array([-(2**31), None, 2**31 - 1] + [17] * 125, pa.int32())
    batches = [
        pa.record_batch(
            [
                pa.array([None, "", "é" * 64, "雪" * 64] * 32, pa.string()),
                pa.DictionaryArray.from_arrays(
                    pa.array([0, None, 1, 31] * 32, pa.int8()), string_base
                ),
                pa.array([-7] * 128, pa.int32()),
                pa.DictionaryArray.from_arrays(
                    pa.array([0, 1, 2, 127] * 32, pa.uint16()), int_base
                ),
            ],
            names=["plain_text", "dict_text", "plain_int", "dict_int"],
        )
    ]
    batches.append(batches[0].slice(0, 0))

    def emit(codec):
        sink = pa.BufferOutputStream()
        options = pa.ipc.IpcWriteOptions(
            metadata_version=pa.ipc.MetadataVersion.V5,
            compression=codec,
            use_threads=False,
        )
        with pa.ipc.new_stream(sink, batches[0].schema, options=options) as writer:
            for batch in batches:
                writer.write_batch(batch)
        data = sink.getvalue().to_pybytes()
        with pa.ipc.open_stream(data) as reader:
            assert reader.schema == batches[0].schema
            replay = list(reader)
        assert len(replay) == len(batches)
        for actual, expected in zip(replay, batches, strict=True):
            for index, column in enumerate(actual.columns):
                if pa.types.is_dictionary(column.type):
                    assert column.indices.equals(expected[index].indices)
                    assert column.dictionary.equals(expected[index].dictionary)
            assert actual.equals(expected)
        return data

    return emit("lz4"), emit(None)


def table_field(data, table, index):
    vtable = table - struct.unpack_from("<i", data, table)[0]
    vsize = struct.unpack_from("<H", data, vtable)[0]
    slot = 4 + 2 * index
    displacement = struct.unpack_from("<H", data, vtable + slot)[0] if slot < vsize else 0
    return table + displacement if displacement else None


def target(data, position):
    return position + struct.unpack_from("<I", data, position)[0]


def table(data, parent, index):
    position = table_field(data, parent, index)
    return None if position is None else target(data, position)


def scalar(data, parent, index, fmt):
    position = table_field(data, parent, index)
    return 0 if position is None else struct.unpack_from(fmt, data, position)[0]


def frames(ipc, compressed):
    position = 0
    while True:
        continuation, length = struct.unpack_from("<II", ipc, position)
        assert continuation == 0xFFFFFFFF
        start = position + 8
        if length == 0:
            assert start == len(ipc)
            return
        metadata = ipc[start:start + length]
        message = target(metadata, 0)
        assert scalar(metadata, message, 0, "<H") == 4  # V5
        kind = scalar(metadata, message, 1, "<B")
        header = table(metadata, message, 2)
        body_length = scalar(metadata, message, 3, "<q")
        body_start = start + length
        position = body_start + body_length
        assert position <= len(ipc)
        if kind == 1:  # Schema
            assert table(metadata, header, 3) is None  # PyArrow omits Schema.features.
            continue
        if kind == 2:  # DictionaryBatch
            assert not scalar(metadata, header, 2, "<B")  # full base
            header = table(metadata, header, 1)
        else:
            assert kind == 3
        compression = table(metadata, header, 3)
        if compressed:
            assert compression is not None
            assert scalar(metadata, compression, 0, "<B") == 0  # LZ4_FRAME
            assert scalar(metadata, compression, 1, "<B") == 0  # BUFFER
        else:
            assert compression is None
        vector = table(metadata, header, 2)
        count = struct.unpack_from("<I", metadata, vector)[0]
        descriptors = [
            dict(zip(("offset", "length"), struct.unpack_from("<qq", metadata, vector + 4 + 16 * i)))
            for i in range(count)
        ]
        yield kind, {"start": body_start, "length": body_length, "wires": descriptors}


def manifest(compressed, plain, codec=None):
    pairs = []
    compressed_kinds = set()
    saw_empty = False
    for (kind, wire), (plain_kind, logical) in zip(
        frames(compressed, True), frames(plain, False), strict=True
    ):
        assert kind == plain_kind
        pairs.append({"wire": wire, "logical": logical})
        for desc, reference in zip(wire["wires"], logical["wires"], strict=True):
            offset, length = desc["offset"], desc["length"]
            expected_start = logical["start"] + reference["offset"]
            expected = plain[expected_start:expected_start + reference["length"]]
            start = wire["start"] + offset
            if length == 0:
                saw_empty = True
                assert expected == b""
                continue
            size = struct.unpack_from("<q", compressed, start)[0]
            payload = compressed[start + 8:start + length]
            if size == -1:
                assert payload == expected
            else:
                assert size == len(expected)
                assert payload[:4] == bytes.fromhex("04224d18")
                assert payload[4] & 0x20  # independent block
                if codec is not None:
                    assert codec.decompress(payload, size).to_pybytes() == expected
                header_length = 7 + (8 if payload[4] & 0x08 else 0)
                block_size = struct.unpack_from("<I", payload, header_length)[0]
                if 0 < block_size < 2**31:
                    compressed_kinds.add(kind)
    assert [kind for kind, _ in frames(compressed, True)] == [2, 2, 3, 3]
    assert compressed_kinds == {2, 3} and saw_empty
    return {
        "compressedSha256": hashlib.sha256(compressed).hexdigest(),
        "plainSha256": hashlib.sha256(plain).hexdigest(),
        "bodies": pairs,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    path = HERE / "manifest.json"
    compressed_path = HERE / "mixed-values-lz4.arrows"
    plain_path = HERE / "mixed-values-plain.arrows"
    compressed, plain = compressed_path.read_bytes(), plain_path.read_bytes()
    codec = None
    if args.regenerate:
        import pyarrow as pa

        assert generate() == (compressed, plain)
        codec = pa.Codec("lz4")
    assert json.loads(path.read_text(encoding="utf-8")) == manifest(compressed, plain, codec)
    print("Arrow IPC LZ4_FRAME fixture: dictionary and record compression and empty buffers verified")


if __name__ == "__main__":
    main()
