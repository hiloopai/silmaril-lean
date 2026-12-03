"""Read an actual Lean-emitted V5 BUFFER/LZ4_FRAME record through independent readers."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import runpy
import struct
import tempfile

import pyarrow as pa

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REFERENCE = runpy.run_path(str(HERE.parent / "arrow-ipc-lz4-multi-oracle/check.py"))
SHA256 = "201751ee91c9a0253357704babc6ccd67b3fbfef4465a84211802e8bab287452"


def audit(wire, lib, text):
    [(kind, batch)] = REFERENCE["IPC"]["frames"](wire, compressed=True)
    assert kind == 3
    data = text.encode("utf-8")
    expected = [
        b"\x05", struct.pack("<iii", -(2**31), 0, 2**31 - 1),
        b"\x05", struct.pack("<iiii", 0, len(data), len(data), len(data)), data,
        b"\x07", bytes(16), b"",
    ]
    body = wire[batch["start"]:batch["start"] + batch["length"]]
    assert len(body) == 1464
    assert len(batch["wires"]) == len(expected)
    end = 0
    for index, (descriptor, logical) in enumerate(zip(batch["wires"], expected, strict=True)):
        offset, length = descriptor["offset"], descriptor["length"]
        assert offset == end and offset % 8 == 0
        end = offset + length + (-length % 8)
        assert body[offset + length:end] == bytes(-length % 8)
        raw = body[offset:offset + length]
        if index == 7:
            assert length == 0 and not logical
            continue
        size, = struct.unpack_from("<q", raw)
        if index != 4:
            assert size == -1 and raw[8:] == logical
            continue
        frame = raw[8:]
        assert size == len(logical) == 66563 and frame[:6] == bytes.fromhex("04224d187c40")
        assert struct.unpack_from("<Q", frame, 6) == (size,)
        assert frame[19:23] == b"\x1fa\x01\x00"  # Literal 'a', saturated match nibble, offset one.
        assert REFERENCE["frame_tags"](frame) == [(False, 267), (True, 1027)]
        assert frame[294:1321] == logical[65536:]  # Original stored slice.
        assert REFERENCE["LZ4"]["reference_decode"](lib, frame, size) == logical
    assert end == len(body)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    wire = args.fixture.read_bytes()
    text = "a" * 65536 + "xy" * 512 + "雪"
    with tempfile.TemporaryDirectory(prefix="arrow-ipc-lz4-multi-writer-") as temp:
        lib = REFERENCE["LZ4"]["build_reference"](Path(temp))
        audit(wire, lib, text)
    with pa.ipc.open_stream(wire) as reader:
        assert reader.schema == pa.schema([
            pa.field("n", pa.int32()), pa.field("t", pa.string()), pa.field("blank", pa.string(), False)
        ])
        [record] = list(reader)
    assert record.to_pylist() == [
        {"n": -(2**31), "t": text, "blank": ""},
        {"n": None, "t": None, "blank": ""},
        {"n": 2**31 - 1, "t": "", "blank": ""},
    ]
    digest = sha256(wire).hexdigest()
    print(f"{len(wire)} bytes, SHA-256 {digest}; PyArrow rows and liblz4 stored/compressed extents passed")
    assert digest == SHA256


if __name__ == "__main__":
    main()
