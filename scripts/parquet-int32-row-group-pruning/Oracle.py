"""Reproduce the nullable row-group fixture and evaluate its queries in PyArrow."""

from hashlib import sha256
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq


FIXTURE = (Path(__file__).resolve().parents[2]
           / "data/parquet-int32-row-group-pruning/nullable.parquet")
SHA256 = "54de0e9bf69701028c48be18eb150829146c1958a8f40637ab2a9eea1052221d"
PAYLOAD = [100, 101, 102, 11, 12, 13, 21, 22, 23, 31, 31, 33]
NUMBERS = [7, 11, 11, -8, None, -3, None, None, None, -4, -4, 0]


def check():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({
        "payload": pa.array(PAYLOAD, pa.int32()),
        "number": pa.array(NUMBERS, pa.int32()),
    })
    sink = pa.BufferOutputStream()
    pq.write_table(table, sink, version="2.6", compression="NONE",
                   data_page_version="1.0", use_dictionary=False,
                   write_page_index=False, write_statistics=True,
                   row_group_size=3, store_schema=False)
    source = sink.getvalue().to_pybytes()
    assert source == FIXTURE.read_bytes()
    assert sha256(source).hexdigest() == SHA256

    parquet = pq.ParquetFile(pa.BufferReader(source))
    assert parquet.num_row_groups == 4
    bounds = []
    for index in range(4):
        group = parquet.metadata.row_group(index)
        assert group.num_rows == 3
        column = group.column(1)
        assert column.path_in_schema == "number"
        stats = column.statistics
        assert stats.physical_type == "INT32"
        bounds.append((stats.min, stats.max, stats.null_count))
    assert bounds == [(7, 11, 0), (-8, -3, 1), (None, None, 3), (-4, 0, 0)]

    rows = parquet.read(use_threads=False)
    assert rows.equals(table)
    for op, literal, expected in [
        (pc.less, 0, [11, 13, 31, 31]),
        (pc.equal, -8, [11]),
        (pc.greater, 0, [100, 101, 102]),
    ]:
        mask = op(rows["number"], pa.scalar(literal, pa.int32()))
        assert pc.filter(rows["payload"], mask, null_selection_behavior="drop").to_pylist() == expected

    # Byte spans used by the Lean fallback and retained-error fixtures.
    footer_start = len(source) - 8 - int.from_bytes(source[-8:-4], "little")
    assert footer_start == 482
    assert source[656:673] == bytes.fromhex("16 00 28 04 0b 00 00 00 18 04 07 00 00 00 11 11 00")
    assert source[1232:-8] == bytes.fromhex("19 2c 1c 00 00 1c 00 00 00")
    assert parquet.metadata.row_group(0).column(0).data_page_offset == 4
    assert parquet.metadata.row_group(3).column(0).data_page_offset == 352
    assert source[4] == source[352] == 0x15
    print(f"PyArrow {pa.__version__} reproduced {SHA256}, all four group bounds, and all three query results.")


if __name__ == "__main__":
    check()
