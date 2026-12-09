"""Reproduce the genuinely reversed physical-schema control.

The file is written with the BYTE_ARRAY leaf first and the INT32 leaf second.
PyArrow 26.0.1 is pinned so the checked fixture can be regenerated without
depending on the order of the selected field arguments in Lean. Thrift is used
only by the separate independent checker.
"""

from importlib.metadata import version
from pathlib import Path
import sys

import pyarrow as pa
import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"


def main(destination: Path) -> None:
    payload = [b"", None, bytes([0xFF, 0, 0x80, 0]), b"x" * 49]
    ordinal = list(range(4))
    table = pa.Table.from_arrays(
        [pa.array(payload, type=pa.binary()), pa.array(ordinal, type=pa.int32())],
        names=["payload", "ordinal"],
    )
    pq.write_table(
        table,
        destination,
        version="2.6",
        data_page_version="1.0",
        compression="NONE",
        use_dictionary=False,
        row_group_size=4,
        write_statistics=True,
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: GenerateReversed.py OUTPUT.parquet")
    main(Path(sys.argv[1]))
