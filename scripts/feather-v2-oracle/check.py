"""Generate and independently reopen the pinned Feather V2 fixtures."""
from pathlib import Path
import hashlib, json, struct

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v2"
OUT.mkdir(parents=True, exist_ok=True)
LZ4_MAGIC = b"\x04\x22\x4d\x18"


def lz4_frame_extent(data, start):
    """Length of the LZ4 frame at `start` and its number of compressed (not
    stored) blocks, read from its own block size words."""
    assert data[start:start + 4] == LZ4_MAGIC
    flags = data[start + 4]
    position = start + 7 + (8 if flags & 0x08 else 0)
    compressed = 0
    while True:
        word = struct.unpack_from("<I", data, position)[0]
        position += 4
        if word == 0:
            break
        compressed += 0 if word & 0x80000000 else 1
        position += (word & 0x7FFFFFFF) + (4 if flags & 0x10 else 0)
    return position + (4 if flags & 0x04 else 0) - start, compressed


ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"


def zstd_frame_extent(data, start):
    """Length of the Zstd frame at `start` and its number of compressed
    (type 2) blocks, read from its own frame and block headers."""
    assert data[start:start + 4] == ZSTD_MAGIC
    descriptor = data[start + 4]
    single = descriptor & 0x20
    dictionary = [0, 1, 2, 4][descriptor & 0x03]
    content = [0 if not single else 1, 2, 4, 8][descriptor >> 6]
    position = start + 5 + (0 if single else 1) + dictionary + content
    compressed = 0
    while True:
        header = int.from_bytes(data[position:position + 3], "little")
        position += 3
        kind, size = (header >> 1) & 3, header >> 3
        compressed += kind == 2
        position += 1 if kind == 1 else size
        if header & 1:
            break
    return position + (4 if descriptor & 0x04 else 0) - start, compressed


def check_compressed_buffers(pa, path, table, codec_name="lz4"):
    """Each body buffer is a length word and a frame that PyArrow's own codec
    expands to the in-memory column buffer prefix."""
    raw = path.read_bytes()
    schema_size = struct.unpack_from("<i", raw, 12)[0]
    record = 8 + 8 + schema_size
    message = pa.ipc.read_message(pa.py_buffer(raw[record:]))
    body = message.body.to_pybytes()
    expected = []
    for column in table.columns:
        buffers = column.chunk(0).buffers()
        expected.extend(buffers[:3] if column.type == pa.string() else buffers[:2])
    codec = pa.Codec(codec_name)
    extent_of = lz4_frame_extent if codec_name == "lz4" else zstd_frame_extent
    position, frames, compressed = 0, 0, 0
    for buffer in expected:
        declared = struct.unpack_from("<q", body, position)[0]
        assert declared >= 0, "no -1 passthrough buffer is expected"
        extent, blocks = extent_of(body, position + 8)
        compressed += blocks
        frame = body[position + 8:position + 8 + extent]
        logical = codec.decompress(frame, decompressed_size=declared).to_pybytes()
        reference = b"" if buffer is None else buffer.to_pybytes()
        assert logical == reference[:declared], (position, logical, reference)
        frames += 1
        position = (position + 8 + extent + 7) // 8 * 8
    assert position == len(body)
    assert compressed > 0, "at least one block is actually compressed"
    return frames, compressed


def write(feather, table, name, compression):
    path = OUT / name
    feather.write_feather(table, path, compression=compression, version=2)
    reopened = feather.read_table(path)
    assert reopened.schema == table.schema
    assert reopened.to_pylist() == table.to_pylist()
    return path


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"n": pa.array([1, None, -7, 2147483647], type=pa.int32()),
                      "text": pa.array(["one", "", None, "é"], type=pa.string())})
    report = []
    for name, compression in [("flat-uncompressed.feather", "uncompressed"),
                              ("flat-lz4.feather", "lz4"),
                              ("flat-zstd.feather", "zstd")]:
        path = write(feather, table, name, compression)
        entry = {"pyarrow": pa.__version__, "writer": "pyarrow.feather.write_feather",
                 "version": 2, "compression": compression, "file": name,
                 "bytes": path.stat().st_size,
                 "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        if compression != "uncompressed":
            entry["frames"], entry["compressedBlocks"] = check_compressed_buffers(
                pa, path, table, compression)
        report.append(entry)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
