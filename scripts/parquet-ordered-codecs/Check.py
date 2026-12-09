"""Independently check the per-chunk codec fixtures with PyArrow 26.0.1.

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

LEAVES = [("label", "BYTE_ARRAY", 1), ("count", "INT32", 0), ("note", "BYTE_ARRAY", 0), ("delta", "INT32", 1)]
ROWS = [
    (b"aaaaaaaaaaaa", 7, b"note-0", None),
    (None, -1, b"", 5),
    (b"", 0, b"note-2 note-2", None),
    (b"\xff\x00" * 8, 2147483647, b"n3", -3),
    (None, -2147483648, b"n4n4n4n4n4n4", 0),
]
CODECS = {
    "mixed-codecs-v1.parquet": ["SNAPPY", "UNCOMPRESSED", "SNAPPY", "SNAPPY"],
    "gzip-leaf-v1.parquet": ["UNCOMPRESSED", "UNCOMPRESSED", "GZIP", "UNCOMPRESSED"],
}
SHA256 = {
    "mixed-codecs-v1.parquet": "14d85ef135f0e44db857b887fefdfba19041bcc92d2e5e52e2798ac64cc6dcfc",
    "gzip-leaf-v1.parquet": "e29ff70543615efb1cfbd128210502ea444e8e6160c141b0f3fddfd55d0df73e",
}

directory = Path(sys.argv[1])
for name, codecs in CODECS.items():
    with pq.ParquetFile(directory / name) as file:
        schema = file.schema
        assert [(schema.column(i).name, schema.column(i).physical_type, schema.column(i).max_definition_level)
                for i in range(len(schema))] == LEAVES
        metadata = file.metadata
        assert [metadata.row_group(g).num_rows for g in range(metadata.num_row_groups)] == [3, 2]
        for group in range(metadata.num_row_groups):
            chunks = [metadata.row_group(group).column(c) for c in range(metadata.num_columns)]
            assert [chunk.compression for chunk in chunks] == codecs
            assert all(not chunk.has_dictionary_page and set(chunk.encodings) <= {"PLAIN", "RLE"} for chunk in chunks)
        table = file.read(use_threads=False)
        assert list(zip(*(table[leaf].to_pylist() for leaf, _, _ in LEAVES), strict=True)) == ROWS
for name, digest in SHA256.items():
    actual = sha256((directory / name).read_bytes()).hexdigest()
    if digest is not None:
        assert actual == digest, (name, actual)
    print(name, actual)
print("ordered four-leaf schema, row groups [3, 2], per-chunk codecs, exact rows")
