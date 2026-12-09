"""Write the ordered flat PLAIN leaf-list fixtures with pinned PyArrow 26.0.1.

`ordered-four-v1.parquet` interleaves BYTE_ARRAY and INT32 leaves, mixes
required and optional nullability, and has two row groups (3 and 2 rows).
`ordered-int64-extra-v1.parquet` adds an INT64 leaf between two supported
leaves; a reader for the INT32/BYTE_ARRAY profile must reject it rather than
skip it.
"""

from importlib.metadata import version
from pathlib import Path
import sys

import pyarrow as pa
import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"

FOUR = pa.schema([
    pa.field("label", pa.binary(), nullable=True),
    pa.field("count", pa.int32(), nullable=False),
    pa.field("note", pa.binary(), nullable=False),
    pa.field("delta", pa.int32(), nullable=True),
])
FOUR_ROWS = {
    "label": [b"a", None, b"", b"\xff\x00", None],
    "count": [7, -1, 0, 2147483647, -2147483648],
    "note": [b"n0", b"", b"n2", b"n3", b"n4"],
    "delta": [None, 5, None, -3, 0],
}

EXTRA = pa.schema([
    pa.field("count", pa.int32(), nullable=False),
    pa.field("wide", pa.int64(), nullable=False),
    pa.field("note", pa.binary(), nullable=True),
])
EXTRA_ROWS = {"count": [1, 2], "wide": [3, 4], "note": [b"x", None]}


def write(table: pa.Table, destination: Path) -> None:
    pq.write_table(
        table,
        destination,
        version="2.6",
        data_page_version="1.0",
        compression="NONE",
        use_dictionary=False,
        row_group_size=3,
        write_statistics=False,
    )


def main(directory: Path) -> None:
    write(pa.Table.from_pydict(FOUR_ROWS, schema=FOUR), directory / "ordered-four-v1.parquet")
    write(pa.Table.from_pydict(EXTRA_ROWS, schema=EXTRA), directory / "ordered-int64-extra-v1.parquet")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: Generate.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]))
