"""Read both Lean-emitted typed V5 files and compare their original buffers."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

ROOT = Path(__file__).resolve().parents[2]
WIRE = runpy.run_path(str(ROOT / "tests/formats/arrow-ipc/lz4-frame/fixture.py"))
PINS = {
    "typed-lz4-file-writer.arrow": "4e9ab9b390296d75df978742e94259f35e5dd56dc08c2833b69910aed00dde96",
    "typed-lz4-file-writer-plain.arrow": "83a3173649ffedd495130a22a5f5e53c081373ac765a11b5222c3ea4e55b3ad7",
}


def schema_features(data, schema, compressed):
    vector = WIRE["table"](data, schema, 3)
    if compressed:
        assert struct.unpack_from("<Iq", data, vector) == (1, 2)  # COMPRESSED_BODY
    else:
        assert vector is None


def layout(data, compressed, *, parse_frames=WIRE["frames"], counts=(2, 2)):
    assert data[:8] == b"ARROW1\x00\x00" and data[-6:] == b"ARROW1"
    footer_size = struct.unpack_from("<I", data, len(data) - 10)[0]
    footer_start = len(data) - 10 - footer_size
    footer = data[footer_start:-10]
    root = WIRE["target"](footer, 0)
    assert WIRE["scalar"](footer, root, 0, "<H") == 4  # V5
    footer_schema = WIRE["table"](footer, root, 1)
    schema_features(footer, footer_schema, compressed)

    continuation, schema_size = struct.unpack_from("<II", data, 8)
    assert continuation == 0xFFFFFFFF and schema_size % 8 == 0
    schema_end = 16 + schema_size
    opening = data[16:schema_end]
    message = WIRE["target"](opening, 0)
    assert WIRE["scalar"](opening, message, 0, "<H") == 4
    assert WIRE["scalar"](opening, message, 1, "<B") == 1
    assert WIRE["scalar"](opening, message, 3, "<q") == 0
    opening_schema = WIRE["table"](opening, message, 2)
    schema_features(opening, opening_schema, compressed)
    assert opening[48:] == footer[footer_schema - (opening_schema - 48):]

    vectors = []
    for slot in (2, 3):
        vector = WIRE["table"](footer, root, slot)
        count = struct.unpack_from("<I", footer, vector)[0]
        vectors.append([struct.unpack_from("<qi4xq", footer, vector + 4 + 24 * i) for i in range(count)])
    assert tuple(map(len, vectors)) == counts
    frames = list(parse_frames(data[schema_end:footer_start], compressed))
    assert [kind for kind, _ in frames] == [2] * counts[0] + [3] * counts[1]
    next_offset = schema_end
    for (_, frame), (offset, metadata, body) in zip(frames, sum(vectors, []), strict=True):
        assert offset == next_offset and metadata % 8 == body % 8 == 0
        assert frame["start"] + schema_end == offset + metadata
        assert frame["length"] == body
        frame["start"] += schema_end
        end = 0
        for buffer in frame["wires"]:
            start, length = buffer["offset"], buffer["length"]
            assert start == (end + 7) // 8 * 8 and start + length <= body
            assert data[frame["start"] + end:frame["start"] + start] == bytes(start - end)
            end = start + length
        assert body == (end + 7) // 8 * 8
        assert data[frame["start"] + end:frame["start"] + body] == bytes(body - end)
        next_offset += metadata + body
    assert next_offset + 8 == footer_start
    assert data[next_offset:footer_start] == b"\xff" * 4 + bytes(4)
    return frames


def check_buffers(compressed, plain):
    codec = pa.Codec("lz4")
    runs = {}
    forms = set()
    for ordinal, ((kind, coded), (other, raw)) in enumerate(
        zip(layout(compressed, True), layout(plain, False), strict=True)
    ):
        assert kind == other
        for index, (wire, logical) in enumerate(zip(coded["wires"], raw["wires"], strict=True)):
            start = coded["start"] + wire["offset"]
            first = raw["start"] + logical["offset"]
            expected = plain[first:first + logical["length"]]
            if not wire["length"]:
                forms.add("empty")
                assert not expected
                continue
            size = struct.unpack_from("<q", compressed, start)[0]
            payload = compressed[start + 8:start + wire["length"]]
            if size == -1:
                forms.add("literal")
                assert payload == expected
                continue
            forms.add("run")
            assert size == len(expected)
            assert payload[:6] == bytes.fromhex("04224d186040")
            assert len(payload) == 26 and struct.unpack_from("<I", payload, 7)[0] == 11
            assert payload[-4:] == bytes(4)
            expanded = codec.decompress(payload, size).to_pybytes()
            assert expanded == expected
            runs[ordinal, index] = expanded
    assert forms == {"empty", "literal", "run"}
    assert runs == {(1, 2): b"z" * 128, (2, 6): bytes(128)}


def check_batches(compressed, plain):
    actual, expected = pa.ipc.open_file(compressed), pa.ipc.open_file(plain)
    assert actual.schema == expected.schema == pa.schema([
        pa.field("label", pa.string()),
        pa.field("amount", pa.dictionary(pa.uint8(), pa.int32())),
        pa.field("count", pa.int32(), nullable=False),
        pa.field("name", pa.dictionary(pa.int16(), pa.string()), nullable=False),
    ])
    assert actual.num_record_batches == expected.num_record_batches == 2
    assert actual.get_batch(1).num_rows == 0
    for ordinal in (1, 0):
        left, right = actual.get_batch(ordinal), expected.get_batch(ordinal)
        assert left.equals(right)
        for pos in (1, 3):
            assert left[pos].indices.equals(right[pos].indices)
            assert left[pos].dictionary.equals(right[pos].dictionary)
            assert left[pos].dictionary_decode().equals(right[pos].dictionary_decode())
    first = actual.get_batch(0)
    assert first[0].to_pylist() == ["α", None, "", "雪"] * 8
    assert first[1].dictionary.to_pylist() == [-(2**31), None, 2**31 - 1, -7]
    assert first[1].indices.to_pylist() == [0, 1, None, 2] * 8
    assert first[1].dictionary_decode().to_pylist() == [-(2**31), None, None, 2**31 - 1] * 8
    assert first[3].indices.to_pylist() == [1, 0, 2, 3] * 8
    assert first[3].dictionary_decode().to_pylist() == [None, "z" * 64, "", "z" * 64] * 8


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
    check_batches(*files)
    print("PyArrow 26.0.1 verified Lean's typed LZ4 file, both schemas, both blocks and all logical buffers")


if __name__ == "__main__":
    main()
