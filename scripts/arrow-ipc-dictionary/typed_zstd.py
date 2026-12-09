"""Reproduce PyArrow 26.0.1 typed ZSTD IPC and compare every logical buffer."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

HERE = Path(__file__).resolve().parents[2] / "tests/formats/arrow-ipc"
WIRE = runpy.run_path(str(HERE / "lz4-frame" / "fixture.py"))
PINS = {
    HERE / "dictionary" / "mixed-values-zstd.arrows": "1564ae10d0ae59b5ec20ed616cbdd76c2ac027d3408ed064e12ac0f5d2b8328f",
    HERE / "lz4-frame" / "mixed-values-plain.arrows": "7a4ebdda660a0a7c9fff8ba179ef88cabae27821948687f1cb3cb68be8458394",
}


def generate():
    # Use the same input columns as the independently pinned LZ4 producer.
    _, source = WIRE["generate"]()
    with pa.ipc.open_stream(source) as reader:
        schema, batches = reader.schema, list(reader)
    result = []
    for codec in ("zstd", None):
        sink = pa.BufferOutputStream()
        options = pa.ipc.IpcWriteOptions(
            metadata_version=pa.ipc.MetadataVersion.V5, compression=codec, use_threads=False
        )
        with pa.ipc.new_stream(sink, schema, options=options) as writer:
            for batch in batches:
                writer.write_batch(batch)
        result.append(sink.getvalue().to_pybytes())
    return result


def frames(ipc, *, feature=None, deltas=False, compressed=True, compression_type=1):
    offset = 0
    while True:
        continuation, size = struct.unpack_from("<II", ipc, offset)
        assert continuation == 0xFFFFFFFF
        if size == 0:
            assert offset + 8 == len(ipc)
            return
        start = offset + 8 + size
        metadata = ipc[offset + 8:start]
        message = WIRE["target"](metadata, 0)
        kind = WIRE["scalar"](metadata, message, 1, "<B")
        length = WIRE["scalar"](metadata, message, 3, "<q")
        header = WIRE["table"](metadata, message, 2)
        assert WIRE["scalar"](metadata, message, 0, "<H") == 4
        if kind == 1:
            assert not length
            features = WIRE["table"](metadata, header, 3)
            if feature is None:
                assert features is None
            else:
                assert features is not None
                expected = (feature,) if isinstance(feature, int) else tuple(feature)
                count, = struct.unpack_from("<I", metadata, features)
                assert count == len(expected)
                assert struct.unpack_from(f"<{count}q", metadata, features + 4) == expected
        else:
            if kind == 2:
                if not deltas:
                    assert not WIRE["scalar"](metadata, header, 2, "<B")
                header = WIRE["table"](metadata, header, 1)
            else:
                assert kind == 3
            codec = WIRE["table"](metadata, header, 3)
            if compressed:
                assert WIRE["scalar"](metadata, codec, 0, "<B") == compression_type
                assert WIRE["scalar"](metadata, codec, 1, "<B") == 0
            else:
                assert codec is None
            vector = WIRE["table"](metadata, header, 2)
            count = struct.unpack_from("<I", metadata, vector)[0]
            buffers = [struct.unpack_from("<qq", metadata, vector + 4 + 16 * i) for i in range(count)]
            yield kind, offset, start, length, vector, buffers
        offset = start + length


def block_types(frame):
    assert frame[:4] == bytes.fromhex("28b52ffd")
    flag = frame[4]
    single = bool(flag & 0x20)
    pos = 5 + (not single) + (0, 1, 2, 4)[flag & 3] + (int(single), 2, 4, 8)[flag >> 6]
    types = set()
    while True:
        header = int.from_bytes(frame[pos:pos + 3], "little")
        kind = (header >> 1) & 3
        types.add(kind)
        assert kind < 3
        pos += 3 + (1 if kind == 1 else header >> 3)
        assert pos <= len(frame)
        if header & 1:
            assert pos + (4 if flag & 4 else 0) == len(frame)
            return types


def compare_buffers(compressed, plain, describe):
    codec = pa.Codec("zstd")
    compressed_kinds = set()
    observed = list(frames(compressed))
    assert [item[0] for item in observed] == [2, 2, 3, 3]
    for wire, logical in zip(observed, WIRE["frames"](plain, compressed=False), strict=True):
        kind, offset, start, length, vector, descriptors = wire
        assert kind == logical[0]
        raw = logical[1]
        if describe:
            print(kind, offset, start, length, offset + 8 + vector, descriptors)
        for (pos, count), ref in zip(descriptors, raw["wires"], strict=True):
            first = raw["start"] + ref["offset"]
            expected = plain[first:first + ref["length"]]
            if not count:
                assert not expected
                continue
            size = struct.unpack_from("<q", compressed, start + pos)[0]
            payload = compressed[start + pos + 8:start + pos + count]
            if size == -1:
                assert payload == expected
                continue
            assert size == len(expected)
            if 2 in block_types(payload):
                compressed_kinds.add(kind)
            assert codec.decompress(payload, size).to_pybytes() == expected
    assert compressed_kinds == {2, 3}


def compare_batches(compressed, plain):
    with pa.ipc.open_stream(compressed) as actual, pa.ipc.open_stream(plain) as expected:
        assert actual.schema == expected.schema
        first, empty = list(actual)
        assert empty.num_rows == 0
        for batch, reference in zip((first, empty), list(expected), strict=True):
            assert batch.equals(reference)
            for pos in (1, 3):
                assert batch[pos].indices.equals(reference[pos].indices)
                assert batch[pos].dictionary.equals(reference[pos].dictionary)
                assert batch[pos].dictionary_decode().equals(reference[pos].dictionary_decode())
        assert first[1].indices.to_pylist()[:4] == [0, None, 1, 31]
        assert first[1].dictionary.to_pylist()[1] is None
        assert first[3].dictionary.to_pylist()[:3] == [-(2**31), None, 2**31 - 1]


def literal_control(compressed, plain):
    """Replace PyArrow's first base bitmap with the literal sentinel."""
    _, metadata, start, _, vector, [(offset, old), *_] = next(frames(compressed))
    _, raw = next(WIRE["frames"](plain, compressed=False))
    descriptor = raw["wires"][0]
    first, count = raw["start"] + descriptor["offset"], descriptor["length"]
    assert count + 8 <= old
    result = bytearray(compressed)
    struct.pack_into("<q", result, metadata + 8 + vector + 4 + 8, 8 + count)
    struct.pack_into("<q", result, start + offset, -1)
    result[start + offset + 8:start + offset + old] = plain[first:first + count] + bytes(old - 8 - count)
    return bytes(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    files = generate()
    for (path, digest), data in zip(PINS.items(), files, strict=True):
        assert data == path.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest
    compare_buffers(*files, args.describe)
    compare_batches(*files)
    literal = literal_control(*files)
    compare_buffers(literal, files[1], False)
    compare_batches(literal, files[1])
    print("PyArrow 26.0.1 verified typed ZSTD dictionary and record blocks, logical buffers and batches")


if __name__ == "__main__":
    main()
