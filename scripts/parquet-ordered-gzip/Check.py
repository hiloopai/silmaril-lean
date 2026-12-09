"""Independently check the GZIP fixtures with PyArrow 26.0.1 and Thrift 0.25.0.

Checks SHA-256, the exact ordered physical schema and definition levels, row
groups, the footer codec id of every chunk (LZ4_RAW is 7, read from the raw
Thrift footer because PyArrow reports both LZ4 ids as "LZ4"), the data page
absence of dictionary pages, encodings, and every row.
"""

from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import struct
import sys

import pyarrow.parquet as pq
from thrift.protocol.TCompactProtocol import TCompactProtocol
from thrift.transport.TTransport import TMemoryBuffer

assert version("pyarrow") == "26.0.1"
assert version("thrift") == "0.25.0"

FILES = {
    "mixed-gzip-v1.parquet": "72a572a5ad40f0b10216aaf4accc7894188356589c3a2fe64d76675d60a10d52",
    "mixed-gzip-v2.parquet": "c2c95f869878827679e41bc14aa6b82868a87a17f56ac936c51415abeda5e558",
}
LEAVES = [("label", "BYTE_ARRAY", 1), ("count", "INT32", 0), ("note", "BYTE_ARRAY", 0), ("delta", "INT32", 1)]
CODEC_IDS = [2, 2, 6, 7]
ROWS = [
    (b"gzip-label-" * 5, 13, b"note-0", None),
    (None, 13, b"", 5),
    (b"", 13, b"note-2 note-2", None),
    (b"\xff\x00" * 8, 2147483647, b"n3", -3),
    (b"gzip-label-" * 2, -2147483648, b"n4n4n4n4n4n4", 0),
]


def skip(protocol, ttype):
    protocol.skip(ttype)


def footer_codec_ids(data):
    """Codec ids from FileMetaData.row_groups[*].columns[*].meta_data.codec (field 4)."""
    length = struct.unpack("<I", data[-8:-4])[0]
    protocol = TCompactProtocol(TMemoryBuffer(data[-8 - length:-8]))
    groups = []
    protocol.readStructBegin()
    while True:
        _, ftype, fid = protocol.readFieldBegin()
        if ftype == 0:
            break
        if fid == 4:
            _, count = protocol.readListBegin()
            for _ in range(count):
                groups.append(row_group_codecs(protocol))
            protocol.readListEnd()
        else:
            skip(protocol, ftype)
        protocol.readFieldEnd()
    return groups


def row_group_codecs(protocol):
    codecs = []
    protocol.readStructBegin()
    while True:
        _, ftype, fid = protocol.readFieldBegin()
        if ftype == 0:
            break
        if fid == 1:
            _, count = protocol.readListBegin()
            for _ in range(count):
                codecs.append(column_codec(protocol))
            protocol.readListEnd()
        else:
            skip(protocol, ftype)
        protocol.readFieldEnd()
    protocol.readStructEnd()
    return codecs


def column_codec(protocol):
    codec = None
    protocol.readStructBegin()
    while True:
        _, ftype, fid = protocol.readFieldBegin()
        if ftype == 0:
            break
        if fid == 3:
            protocol.readStructBegin()
            while True:
                _, mtype, mid = protocol.readFieldBegin()
                if mtype == 0:
                    break
                if mid == 4:
                    codec = protocol.readI32()
                else:
                    skip(protocol, mtype)
                protocol.readFieldEnd()
            protocol.readStructEnd()
        else:
            skip(protocol, ftype)
        protocol.readFieldEnd()
    protocol.readStructEnd()
    return codec


directory = Path(sys.argv[1])
for name, digest in FILES.items():
    path = directory / name
    data = path.read_bytes()
    assert footer_codec_ids(data) == [CODEC_IDS, CODEC_IDS]
    with pq.ParquetFile(path) as file:
        schema = file.schema
        assert [(schema.column(i).name, schema.column(i).physical_type, schema.column(i).max_definition_level)
                for i in range(len(schema))] == LEAVES
        metadata = file.metadata
        assert [metadata.row_group(g).num_rows for g in range(metadata.num_row_groups)] == [3, 2]
        for group in range(metadata.num_row_groups):
            for column in range(metadata.num_columns):
                chunk = metadata.row_group(group).column(column)
                assert not chunk.has_dictionary_page and set(chunk.encodings) <= {"PLAIN", "RLE"}
        table = file.read(use_threads=False)
        assert list(zip(*(table[leaf].to_pylist() for leaf, _, _ in LEAVES), strict=True)) == ROWS
    actual = sha256(data).hexdigest()
    if digest is not None:
        assert actual == digest, (name, actual)
    print(name, actual)
print("ordered four-leaf schema, row groups [3, 2], codec ids [2, 2, 6, 7], exact rows, V1 and V2")
