"""Read the Lean-emitted Arrow LZ4 buffer fixture with PyArrow 26.0.1."""
import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

ROOT = Path(__file__).resolve().parents[2]
SHA256 = "c351c51f8001eac11eb686a382fa77d0fb2db82685c079433728996a8cb4e949"


def check_wire(ipc, values):
    frames = runpy.run_path(str(ROOT / "tests/formats/arrow-ipc/lz4-frame/fixture.py"))["frames"]
    [(kind, layout)] = frames(ipc, compressed=True)
    assert kind == 3 and layout["length"] == 144
    body = ipc[layout["start"]:layout["start"] + layout["length"]]
    wires = [(desc["offset"], desc["length"]) for desc in layout["wires"]]
    assert wires == [(0, 0), (0, 34), (40, 10), (56, 87)]
    empty, compressed, literal, stored = [body[offset:offset + size] for offset, size in wires]
    assert empty == b""
    assert literal == struct.pack("<q", -1) + b"\xfd\xff"
    assert body[34:40] == body[50:56] == bytes(6) and body[143:] == b"\0"

    codec = pa.Codec("lz4")
    for wire, expected, is_stored in [
        (compressed, bytes(64), False),
        (stored, struct.pack("<16i", *values), True),
    ]:
        assert struct.unpack_from("<q", wire)[0] == len(expected)
        frame = wire[8:]
        assert frame[:6] == bytes.fromhex("04224d186040")
        word = struct.unpack_from("<I", frame, 7)[0]
        assert word == (2**31 + 64 if is_stored else 11)
        assert frame[11 + (word & (2**31 - 1)):] == bytes(4)
        assert codec.decompress(frame, len(expected)).to_pybytes() == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    ipc = args.fixture.read_bytes()
    assert hashlib.sha256(ipc).hexdigest() == SHA256
    values = [-(2**31), 0, 2**31 - 1, *range(13)]
    check_wire(ipc, values)
    expected = values.copy()
    expected[1] = None
    with pa.ipc.open_stream(ipc) as reader:
        assert reader.schema == pa.schema([
            pa.field("repeated", pa.int32(), nullable=False),
            pa.field("nullable", pa.int32()),
        ])
        [batch] = list(reader)
    assert batch[0].to_pylist() == [0] * 16
    assert batch[1].to_pylist() == expected
    print("PyArrow 26.0.1 verified Lean's Arrow IPC and both independent LZ4 blocks")


if __name__ == "__main__":
    main()
