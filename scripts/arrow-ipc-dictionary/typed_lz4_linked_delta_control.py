"""Read a separately labeled linked-flag control derived from the pinned delta stream.

The control only clears the independent-block flag and recomputes each LZ4
header checksum. Its blocks contain no cross-block references, so the #7313
liblz4 fixture remains the evidence for actual history use.
"""

import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

HERE = Path(__file__).resolve().parent
ORACLE = runpy.run_path(str(HERE / "typed_lz4_deltas.py"))


def xxh32(data, seed=0):
    def rol(value, bits):
        return ((value << bits) | (value >> (32 - bits))) & 0xFFFFFFFF

    def round_(acc, value):
        return rol((acc + value * 0x85EBCA77) & 0xFFFFFFFF, 13) * 0x9E3779B1 & 0xFFFFFFFF

    def merge(acc, value):
        acc ^= round_(0, value)
        return (acc * 0x9E3779B1 + 0x165667B1) & 0xFFFFFFFF

    length = len(data)
    index = 0
    if length >= 16:
        v1 = (seed + 0x9E3779B1 + 0x85EBCA77) & 0xFFFFFFFF
        v2 = (seed + 0x85EBCA77) & 0xFFFFFFFF
        v3 = seed & 0xFFFFFFFF
        v4 = (seed - 0x9E3779B1) & 0xFFFFFFFF
        while index <= length - 16:
            v1, v2, v3, v4 = (round_(v1, struct.unpack_from("<I", data, index)[0]),
                              round_(v2, struct.unpack_from("<I", data, index + 4)[0]),
                              round_(v3, struct.unpack_from("<I", data, index + 8)[0]),
                              round_(v4, struct.unpack_from("<I", data, index + 12)[0]))
            index += 16
        value = (rol(v1, 1) + rol(v2, 7) + rol(v3, 12) + rol(v4, 18)) & 0xFFFFFFFF
        value = merge(value, v1)
        value = merge(value, v2)
        value = merge(value, v3)
        value = merge(value, v4)
    else:
        value = (seed + 0x165667B1) & 0xFFFFFFFF
    value = (value + length) & 0xFFFFFFFF
    while index <= length - 4:
        value = (value + struct.unpack_from("<I", data, index)[0] * 0xC2B2AE3D) & 0xFFFFFFFF
        value = (rol(value, 17) * 0x27D4EB2F) & 0xFFFFFFFF
        index += 4
    while index < length:
        value = (value + data[index] * 0x165667B1) & 0xFFFFFFFF
        value = (rol(value, 11) * 0x9E3779B1) & 0xFFFFFFFF
        index += 1
    value ^= value >> 15
    value = value * 0x85EBCA77 & 0xFFFFFFFF
    value ^= value >> 13
    value = value * 0xC2B2AE3D & 0xFFFFFFFF
    return value ^ (value >> 16)


def linked_control(source):
    output = bytearray(source)
    for _, _, start, _, _, descriptors in ORACLE["FRAMES"](source, deltas=True, compression_type=0):
        for position, extent in descriptors:
            if extent == 0:
                continue
            frame = start + position + 8
            if struct.unpack_from("<q", output, frame)[0] == -1:
                continue
            assert output[frame + 4] & 0x20
            output[frame + 4] &= ~0x20
            descriptor = bytes(output[frame + 4:frame + 6])
            output[frame + 6] = (xxh32(descriptor) >> 8) & 0xFF
    return bytes(output)


def main():
    schema, snapshots, supplied = ORACLE["case"]()
    coded, plain = ORACLE["generate"](schema, snapshots + [snapshots[-1]], supplied + [[[], [], [], []]])
    control = linked_control(coded)
    with pa.ipc.open_stream(control) as reader:
        batches = list(reader)
    with pa.ipc.open_stream(plain) as reader:
        reference = list(reader)
    assert len(batches) == len(reference)
    for got, want in zip(batches, reference, strict=True):
        assert got.equals(want)
    print("PyArrow 26.0.1 read the separately labeled linked-flag delta control")
    print("linked-control SHA-256", hashlib.sha256(control).hexdigest())


if __name__ == "__main__":
    main()
