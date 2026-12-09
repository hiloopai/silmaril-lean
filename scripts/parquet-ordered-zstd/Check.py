"""Independently check the ZSTD/Snappy/uncompressed fixture with PyArrow 26.0.1.

Checks SHA-256, the exact ordered physical schema and definition levels, row
groups, the codec of every chunk, absence of dictionary pages, encodings, and
every row.
"""

from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import sys

import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"

NAME = "mixed-zstd-v1.parquet"
DIGEST = "96d9abbbe44b8a83879032dc2b6fb50c2bddf16eaa9b65396739b9cf5b32f834"
LEAVES = [("label", "BYTE_ARRAY", 1), ("count", "INT32", 0), ("note", "BYTE_ARRAY", 0), ("delta", "INT32", 1)]
CODECS = ["ZSTD", "ZSTD", "SNAPPY", "UNCOMPRESSED"]
ROWS = [
    (b"zstd-label-" * 4, 7, b"note-0", None),
    (None, 7, b"", 5),
    (b"", 7, b"note-2 note-2", None),
    (b"\xff\x00" * 8, 2147483647, b"n3", -3),
    (b"zstd-label-" * 2, -2147483648, b"n4n4n4n4n4n4", 0),
]

path = Path(sys.argv[1]) / NAME
with pq.ParquetFile(path) as file:
    schema = file.schema
    assert [(schema.column(i).name, schema.column(i).physical_type, schema.column(i).max_definition_level)
            for i in range(len(schema))] == LEAVES
    metadata = file.metadata
    assert [metadata.row_group(g).num_rows for g in range(metadata.num_row_groups)] == [3, 2]
    for group in range(metadata.num_row_groups):
        chunks = [metadata.row_group(group).column(c) for c in range(metadata.num_columns)]
        assert [chunk.compression for chunk in chunks] == CODECS
        assert all(not chunk.has_dictionary_page and set(chunk.encodings) <= {"PLAIN", "RLE"} for chunk in chunks)
    table = file.read(use_threads=False)
    assert list(zip(*(table[leaf].to_pylist() for leaf, _, _ in LEAVES), strict=True)) == ROWS
actual = sha256(path.read_bytes()).hexdigest()
if DIGEST is not None:
    assert actual == DIGEST, actual
print(NAME, actual)
print("ordered four-leaf schema, row groups [3, 2], ZSTD/ZSTD/SNAPPY/UNCOMPRESSED chunks, exact rows")
