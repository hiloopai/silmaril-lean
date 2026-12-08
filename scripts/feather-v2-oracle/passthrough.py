"""Independently reopen the arrow-rs BUFFER/LZ4_FRAME passthrough fixture.

`flat-lz4-passthrough.feather` is written by the upstream arrow-rs 60.2.0 IPC
FileWriter (`arrow-rs-writer/`). This check uses only PyArrow 26.0.1:

* PyArrow reopens the file as the expected ordered table;
* the single record body is walked buffer by buffer, in physical order. Each
  buffer is compared with the in-memory column buffer: a `-1` length word
  must be followed by exactly the logical bytes, and a non-negative word must
  be an LZ4 frame that `pyarrow.Codec("lz4")` expands to them;
* at least one buffer uses `-1` and at least one is compressed.
"""
from pathlib import Path
import hashlib, json, struct

FIXTURE = Path(__file__).resolve().parents[2] / "tests/formats/feather-v2/flat-lz4-passthrough.feather"
LZ4_MAGIC = b"\x04\x22\x4d\x18"


def lz4_frame_extent(data, start):
    assert data[start:start + 4] == LZ4_MAGIC
    flags = data[start + 4]
    position = start + 7 + (8 if flags & 0x08 else 0)
    while True:
        word = struct.unpack_from("<I", data, position)[0]
        position += 4
        if word == 0:
            break
        position += (word & 0x7FFFFFFF) + (4 if flags & 0x10 else 0)
    return position + (4 if flags & 0x04 else 0) - start


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"n": pa.array([1, None, -7, 2147483647], type=pa.int32()),
                      "text": pa.array(["one" * 40, "", None, "é"], type=pa.string())})
    raw = FIXTURE.read_bytes()
    assert feather.read_table(FIXTURE).equals(table)
    schema_size = struct.unpack_from("<i", raw, 12)[0]
    message = pa.ipc.read_message(pa.py_buffer(raw[16 + schema_size:]))
    body = message.body.to_pybytes()
    logical = [table.column("n").chunk(0).buffers()[0], table.column("n").chunk(0).buffers()[1]]
    logical += table.column("text").chunk(0).buffers()[:3]
    sizes = [1, 16, 1, 20, 122]
    codec, position, prefixes = pa.Codec("lz4"), 0, []
    for buffer, size in zip(logical, sizes):
        reference = buffer.to_pybytes()[:size]
        word = struct.unpack_from("<q", body, position)[0]
        if word == -1:
            payload = body[position + 8:position + 8 + size]
            extent = size
        else:
            assert word == size
            extent = lz4_frame_extent(body, position + 8)
            payload = codec.decompress(body[position + 8:position + 8 + extent],
                                       decompressed_size=word).to_pybytes()
        assert payload == reference, (position, payload, reference)
        prefixes.append(word)
        position = (position + 8 + extent + 7) // 8 * 8
    assert position == len(body)
    assert -1 in prefixes and any(word > 0 for word in prefixes)
    print(json.dumps({"file": FIXTURE.name, "bytes": len(raw),
                      "sha256": hashlib.sha256(raw).hexdigest(),
                      "lengthWords": prefixes}, indent=2))


if __name__ == "__main__":
    main()
