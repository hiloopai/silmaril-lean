"""Build a Feather V2 file whose two record batches use different body codecs.

PyArrow 26.0.1 chooses one codec per writer, so this script splices whole IPC
messages produced by PyArrow itself:

1. `write_feather(..., chunksize=2)` writes the four-row table as two
   two-row batches, once with LZ4 and once uncompressed.
2. The mixed file is the uncompressed file's magic and Schema message, then
   record 0 from the LZ4 file and record 1 from the uncompressed file, both
   copied verbatim, then the uncompressed file's EOS and footer. The only
   change to the footer is the two Block structs: their offset,
   metaDataLength and bodyLength are rewritten for the new record positions.
3. PyArrow reopens the spliced file and must return the original table.

Message boundaries come from each file's own framing: continuation word,
metadata length, and the body length that `pyarrow.ipc.read_message` reports.
"""
from pathlib import Path
import hashlib, json, struct

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v2"


def messages(raw):
    """(offset, metadata length incl. envelope, body length) of every message
    from offset 8 up to the EOS marker."""
    import pyarrow as pa
    out, position = [], 8
    while True:
        continuation, size = struct.unpack_from("<Ii", raw, position)
        assert continuation == 0xFFFFFFFF
        if size == 0:
            return out, position
        message = pa.ipc.read_message(pa.py_buffer(raw[position:]))
        out.append((position, 8 + size, message.body.size))
        position += 8 + size + message.body.size


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"n": pa.array([1, None, -7, 2147483647], type=pa.int32()),
                      "text": pa.array(["one", "", None, "é"], type=pa.string())})
    sources = {}
    for codec in ("lz4", "uncompressed"):
        path = OUT / f"_mixed-{codec}.tmp"
        feather.write_feather(table, path, compression=codec, version=2, chunksize=2)
        sources[codec] = path.read_bytes()
        path.unlink()
    plain, lz4 = sources["uncompressed"], sources["lz4"]
    plain_messages, plain_eos = messages(plain)
    lz4_messages, _ = messages(lz4)
    schema, record0_plain, record1 = plain_messages
    lz4_schema, record0, _ = lz4_messages
    assert plain[schema[0]:schema[0] + schema[1]] == lz4[lz4_schema[0]:lz4_schema[0] + lz4_schema[1]]

    def chunk(raw, message):
        return raw[message[0]:message[0] + message[1] + message[2]]

    head = plain[:schema[0] + schema[1]]
    body0, body1 = chunk(lz4, record0), chunk(plain, record1)
    new0 = (len(head), record0[1], record0[2])
    new1 = (len(head) + len(body0), record1[1], record1[2])
    footer_length = struct.unpack_from("<i", plain, len(plain) - 10)[0]
    footer = bytearray(plain[len(plain) - 10 - footer_length:len(plain) - 10])
    for old, new in ((record0_plain, new0), (record1, new1)):
        packed = struct.pack("<qi4xq", *old)
        assert footer.count(packed) == 1
        index = footer.index(packed)
        footer[index:index + 24] = struct.pack("<qi4xq", *new)
    eos = plain[plain_eos:plain_eos + 8]
    mixed = (head + body0 + body1 + eos + bytes(footer)
             + struct.pack("<i", footer_length) + b"ARROW1")
    path = OUT / "mixed-lz4-uncompressed.feather"
    path.write_bytes(mixed)
    reopened = feather.read_table(path)
    assert reopened.schema == table.schema and reopened.to_pylist() == table.to_pylist()
    print(json.dumps({"pyarrow": pa.__version__, "file": path.name, "bytes": len(mixed),
                      "sha256": hashlib.sha256(mixed).hexdigest(),
                      "blocks": [list(new0), list(new1)],
                      "codecs": ["lz4", "uncompressed"]}, indent=2))


if __name__ == "__main__":
    main()
