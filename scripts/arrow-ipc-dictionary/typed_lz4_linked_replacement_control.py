"""Read a separately labeled linked-flag control for the pinned replacement stream."""

import hashlib
import runpy
import struct

import pyarrow as pa

CONTROL = runpy.run_path(__file__.replace("typed_lz4_linked_replacement_control.py",
                                           "typed_lz4_linked_delta_control.py"))
SOURCE = runpy.run_path(__file__.replace("typed_lz4_linked_replacement_control.py",
                                         "typed_lz4_replacements.py"))
FRAMES = runpy.run_path(__file__.replace("typed_lz4_linked_replacement_control.py",
                                         "typed_lz4_deltas.py"))["FRAMES"]


def linked_control(source):
    output = bytearray(source)
    for _, _, start, _, _, descriptors in FRAMES(source, deltas=True, compression_type=0):
        for position, extent in descriptors:
            if extent == 0:
                continue
            frame = start + position + 8
            if struct.unpack_from("<q", output, frame)[0] == -1:
                continue
            assert output[frame + 4] & 0x20
            output[frame + 4] &= ~0x20
            descriptor = bytes(output[frame + 4:frame + 6])
            output[frame + 6] = (CONTROL["xxh32"](descriptor) >> 8) & 0xFF
    return bytes(output)


def main():
    coded, _, plain = SOURCE["generate"]()
    control = linked_control(coded)
    with pa.ipc.open_stream(control) as reader:
        batches = list(reader)
    with pa.ipc.open_stream(plain) as reader:
        reference = list(reader)
    assert len(batches) == len(reference)
    for got, want in zip(batches, reference, strict=True):
        assert got.equals(want)
    print("PyArrow 26.0.1 read the separately labeled linked-flag replacement control")
    print("linked-replacement-control SHA-256", hashlib.sha256(control).hexdigest())


if __name__ == "__main__":
    main()
