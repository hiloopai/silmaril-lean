"""Write the per-chunk codec fixtures with pinned PyArrow 26.0.1.

`mixed-codecs-v1.parquet` has four flat PLAIN leaves in two row groups (3 and 2
rows). `label` and `note` (BYTE_ARRAY) and `delta` (INT32) are raw Snappy;
`count` (INT32) is uncompressed. `gzip-leaf-v1.parquet` compresses one leaf
with GZIP; a reader for the uncompressed/Snappy profile must reject it.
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
    "label": [b"aaaaaaaaaaaa", None, b"", b"\xff\x00" * 8, None],
    "count": [7, -1, 0, 2147483647, -2147483648],
    "note": [b"note-0", b"", b"note-2 note-2", b"n3", b"n4n4n4n4n4n4"],
    "delta": [None, 5, None, -3, 0],
}


def write(destination: Path, compression: dict) -> None:
    pq.write_table(
        pa.Table.from_pydict(ROWS, schema=SCHEMA),
        destination,
        version="2.6",
        data_page_version="1.0",
        compression=compression,
        use_dictionary=False,
        row_group_size=3,
        write_statistics=False,
    )


def main(directory: Path) -> None:
    write(directory / "mixed-codecs-v1.parquet",
          {"label": "snappy", "count": "none", "note": "snappy", "delta": "snappy"})
    write(directory / "gzip-leaf-v1.parquet",
          {"label": "none", "count": "none", "note": "gzip", "delta": "none"})


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: Generate.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]))
