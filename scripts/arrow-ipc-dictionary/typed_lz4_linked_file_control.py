"""Read a labeled linked-dispatch control for the pinned typed LZ4 IPC file."""
import hashlib
import runpy
import struct

import pyarrow as pa

SOURCE = runpy.run_path(__file__.replace("typed_lz4_linked_file_control.py", "typed_lz4_file.py"))
STREAM = SOURCE["STREAM"]
CONTROL = runpy.run_path(__file__.replace("typed_lz4_linked_file_control.py", "typed_lz4_linked_delta_control.py"))


def linked_control(source):
    output = bytearray(source)
    _, _, frames = SOURCE["layout"](source, True)
    for _, frame in frames:
        for wire in frame["wires"]:
            if wire["length"] == 0:
                continue
            first = 8 + frame["start"] + wire["offset"]
            size = struct.unpack_from("<q", output, first)[0]
            if size == -1:
                continue
            header = first + 8
            assert output[header:header + 4] == bytes.fromhex("04224d18")
            assert output[header + 4] & 0x20
            output[header + 4] &= ~0x20
            descriptor = bytes(output[header + 4:header + 6])
            output[header + 6] = CONTROL["xxh32"](descriptor) >> 8 & 0xFF
    return bytes(output)


def main():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    coded, plain = SOURCE["generate"]()
    control = linked_control(coded)
    with pa.ipc.open_file(control) as reader:
        got = [reader.get_batch(i) for i in range(reader.num_record_batches)]
    with pa.ipc.open_file(plain) as reader:
        want = [reader.get_batch(i) for i in range(reader.num_record_batches)]
    assert len(got) == len(want)
    for left, right in zip(got, want, strict=True):
        assert left.equals(right)
    print("PyArrow 26.0.1 read the separately labeled linked-dispatch file control")
    print("linked-file-control SHA-256", hashlib.sha256(control).hexdigest())


if __name__ == "__main__":
    main()
