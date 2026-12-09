"""Write the per-chunk ZSTD/Snappy/uncompressed fixture with pinned PyArrow 26.0.1.

`mixed-zstd-v1.parquet` has four flat PLAIN leaves in two row groups (3 and 2
rows): `label` (BYTE_ARRAY) and `count` (INT32) are ZSTD, `note` (BYTE_ARRAY)
is raw Snappy and `delta` (INT32) is uncompressed.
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
    "label": [b"zstd-label-" * 4, None, b"", b"\xff\x00" * 8, b"zstd-label-" * 2],
    "count": [7, 7, 7, 2147483647, -2147483648],
    "note": [b"note-0", b"", b"note-2 note-2", b"n3", b"n4n4n4n4n4n4"],
    "delta": [None, 5, None, -3, 0],
}


def main(directory: Path) -> None:
    pq.write_table(
        pa.Table.from_pydict(ROWS, schema=SCHEMA),
        directory / "mixed-zstd-v1.parquet",
        version="2.6",
        data_page_version="1.0",
        compression={"label": "zstd", "count": "zstd", "note": "snappy", "delta": "none"},
        use_dictionary=False,
        row_group_size=3,
        write_statistics=False,
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: Generate.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]))
