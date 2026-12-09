"""Independently read the Lean-emitted typed LZ4 stream with PyArrow 26.0.1."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

ROOT = Path(__file__).resolve().parents[2]
SHA256 = "9886d8eec6ea684acc1a2e6cc90775fc6d53805c0b36c2ce020199e873310f2e"


def check_buffers(ipc):
    oracle = runpy.run_path(str(ROOT / "tests/formats/arrow-ipc/lz4-frame/fixture.py"))
    continuation, size = struct.unpack_from("<II", ipc)
    assert continuation == 0xFFFFFFFF and size > 0 and size % 8 == 0
    schema = ipc[8:8 + size]
    message = oracle["target"](schema, 0)
    assert oracle["scalar"](schema, message, 0, "<H") == 4  # V5
    assert oracle["scalar"](schema, message, 1, "<B") == 1  # Schema
    assert oracle["scalar"](schema, message, 3, "<q") == 0
    header = oracle["table"](schema, message, 2)
    features = oracle["table"](schema, header, 3)
    assert struct.unpack_from("<Iq", schema, features) == (1, 2)  # COMPRESSED_BODY

    ipc = ipc[8 + size:]
    physical = list(oracle["frames"](ipc, compressed=True))
    assert [kind for kind, _ in physical] == [2, 2, 3, 3]
    assert [body["length"] for _, body in physical] == [88, 40, 408, 16]
    codec = pa.Codec("lz4")
    runs = {}
    forms = set()
    for frame, (_, body) in enumerate(physical):
        previous_end = 0
        for ordinal, descriptor in enumerate(body["wires"]):
            offset, length = descriptor["offset"], descriptor["length"]
            assert offset == (previous_end + 7) // 8 * 8
            assert offset + length <= body["length"]
            start = body["start"] + offset
            assert ipc[body["start"] + previous_end:start] == bytes(offset - previous_end)
            previous_end = offset + length
            if not length:
                forms.add("empty")
                continue
            size = struct.unpack_from("<q", ipc, start)[0]
            if size == -1:
                forms.add("literal")
                assert length > 8
                continue
            forms.add("compressed")
            payload = ipc[start + 8:start + length]
            assert payload[:6] == bytes.fromhex("04224d186040")
            assert struct.unpack_from("<I", payload, 7)[0] == 11  # One compressed block.
            assert len(payload) == 26 and payload[-4:] == bytes(4)
            runs[frame, ordinal] = codec.decompress(payload, size).to_pybytes()
        assert body["length"] == (previous_end + 7) // 8 * 8
        assert ipc[body["start"] + previous_end:body["start"] + body["length"]] == bytes(
            body["length"] - previous_end
        )
    assert forms == {"compressed", "empty", "literal"}
    assert runs == {(0, 2): b"z" * 128, (2, 6): bytes(128)}


def check_rows(ipc):
    schema = pa.schema([
        pa.field("label", pa.string()),
        pa.field("amount", pa.dictionary(pa.uint8(), pa.int32())),
        pa.field("count", pa.int32(), nullable=False),
        pa.field("name", pa.dictionary(pa.int16(), pa.string()), nullable=False),
    ])
    text = "z" * 64
    with pa.ipc.open_stream(ipc) as reader:
        assert reader.schema == schema
        first, empty = list(reader)
    assert first[0].to_pylist() == ["α", None, "", "雪"] * 8
    assert first[2].to_pylist() == [0] * 32
    assert empty.num_rows == 0
    for batch, repeats in [(first, 8), (empty, 0)]:
        assert batch.schema == schema
        amount, name = batch[1], batch[3]
        assert amount.dictionary.to_pylist() == [-(2**31), None, 2**31 - 1, -7]
        assert name.dictionary.to_pylist() == [text, None, "", text]
        assert amount.indices.to_pylist() == [0, 1, None, 2] * repeats
        assert name.indices.to_pylist() == [1, 0, 2, 3] * repeats
        assert amount.dictionary_decode().to_pylist() == [-(2**31), None, None, 2**31 - 1] * repeats
        assert name.dictionary_decode().to_pylist() == [None, text, "", text] * repeats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    ipc = args.fixture.read_bytes()
    check_buffers(ipc)
    check_rows(ipc)
    assert hashlib.sha256(ipc).hexdigest() == SHA256
    print("PyArrow 26.0.1 read the typed LZ4 writer fixture and decoded its base and record runs")


if __name__ == "__main__":
    main()
