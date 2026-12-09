"""Independently check the ordered leaf-list fixtures with PyArrow 26.0.1.

Checks the exact ordered physical schema, nullability, row-group sizes, codec,
absence of dictionary pages, and every row, then the SHA-256 of each file.
"""

from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import sys

import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"

FOUR = [("label", "BYTE_ARRAY", 1), ("count", "INT32", 0), ("note", "BYTE_ARRAY", 0), ("delta", "INT32", 1)]
FOUR_ROWS = [
    (b"a", 7, b"n0", None),
    (None, -1, b"", 5),
    (b"", 0, b"n2", None),
    (b"\xff\x00", 2147483647, b"n3", -3),
    (None, -2147483648, b"n4", 0),
]
EXTRA = [("count", "INT32", 0), ("wide", "INT64", 0), ("note", "BYTE_ARRAY", 1)]
SHA256 = {
    "ordered-four-v1.parquet": "baf64a4024c540ed35c9a9c362a3eef0662a10c5c5fafb8f0103433090df8908",
    "ordered-int64-extra-v1.parquet": "ac01f89aa5785909910f405716c477fb995af768059bf8729303631117ba309b",
}


def leaves(file):
    schema = file.schema
    return [(schema.column(i).name, schema.column(i).physical_type, schema.column(i).max_definition_level)
            for i in range(len(schema))]


def plain_uncompressed(file):
    for group in range(file.metadata.num_row_groups):
        for column in range(file.metadata.num_columns):
            chunk = file.metadata.row_group(group).column(column)
            assert chunk.compression == "UNCOMPRESSED" and not chunk.has_dictionary_page
            assert set(chunk.encodings) <= {"PLAIN", "RLE"}, chunk.encodings


directory = Path(sys.argv[1])
with pq.ParquetFile(directory / "ordered-four-v1.parquet") as four:
    assert leaves(four) == FOUR
    assert [four.metadata.row_group(g).num_rows for g in range(four.metadata.num_row_groups)] == [3, 2]
    plain_uncompressed(four)
    table = four.read(use_threads=False)
    assert table.column_names == [name for name, _, _ in FOUR]
    assert list(zip(*(table[name].to_pylist() for name, _, _ in FOUR), strict=True)) == FOUR_ROWS
with pq.ParquetFile(directory / "ordered-int64-extra-v1.parquet") as extra:
    assert leaves(extra) == EXTRA
reversed_path = directory.parent / "parquet-plain-byte-array-file" / "reversed-plain-v1.parquet"
with pq.ParquetFile(reversed_path) as reversed_pair:
    assert leaves(reversed_pair) == [("payload", "BYTE_ARRAY", 1), ("ordinal", "INT32", 0)]
    plain_uncompressed(reversed_pair)
    table = reversed_pair.read(use_threads=False)
    assert list(zip(table["payload"].to_pylist(), table["ordinal"].to_pylist(), strict=True)) == [
        (None, 0), (b"", 1), (b"xy", 2), (b"z", 3)]
for name, digest in SHA256.items():
    actual = sha256((directory / name).read_bytes()).hexdigest()
    if digest is not None:
        assert actual == digest, (name, actual)
    print(name, actual)
print("ordered four-leaf schema, row groups [3, 2], exact rows; INT64 extra-leaf control schema; reversed pair rows")
