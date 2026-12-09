"""Write the per-chunk LZ4_RAW fixture with pinned PyArrow 26.0.1.

`mixed-lz4raw-v1.parquet` has four flat PLAIN leaves in two row groups (3 and 2
rows): `label` (BYTE_ARRAY) and `count` (INT32) are LZ4_RAW, `note`
(BYTE_ARRAY) is ZSTD and `delta` (INT32) is raw Snappy. Data pages are V1.
`mixed-lz4raw-v2.parquet` is the same table with V2 data pages.
"""

from importlib.metadata import version
from pathlib import Path
import sys

import pyarrow as pa
import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"

SCHEMA = pa.schema([
    pa.field("label", pa.binary(), nullable=True),
    pa.field("count", pa.int32(), nullable=False),
    pa.field("note", pa.binary(), nullable=False),
    pa.field("delta", pa.int32(), nullable=True),
])
ROWS = {
    "label": [b"lz4-label-" * 5, None, b"", b"\xff\x00" * 8, b"lz4-label-" * 2],
    "count": [11, 11, 11, 2147483647, -2147483648],
    "note": [b"note-0", b"", b"note-2 note-2", b"n3", b"n4n4n4n4n4n4"],
    "delta": [None, 5, None, -3, 0],
}
CODECS = {"label": "lz4_raw", "count": "lz4_raw", "note": "zstd", "delta": "snappy"}


def write(destination: Path, page_version: str) -> None:
    pq.write_table(
        pa.Table.from_pydict(ROWS, schema=SCHEMA),
        destination,
        version="2.6",
        data_page_version=page_version,
        compression=CODECS,
        use_dictionary=False,
        row_group_size=3,
        write_statistics=False,
    )


def main(directory: Path) -> None:
    write(directory / "mixed-lz4raw-v1.parquet", "1.0")
    write(directory / "mixed-lz4raw-v2.parquet", "2.0")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: Generate.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]))
