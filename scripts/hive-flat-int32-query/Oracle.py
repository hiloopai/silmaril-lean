"""Compare the Lean query output with full PyArrow group reads in Hive path order."""

from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.dataset as ds
import pyarrow.parquet as pq


DATA = Path(__file__).resolve().parents[2] / "data"
EMPTY_SHA256 = "126591d5de60c8516dd4de70d5752688d98b20a9e979aaf875edf9a146bdd98f"
NULLABLE_SHA256 = "54de0e9bf69701028c48be18eb150829146c1958a8f40637ab2a9eea1052221d"
LISTING = [
    "year=9/z.parquet", "year=7/empty.parquet", "year=%37/a.parquet",
    "year=2/rejected.parquet", "year=%37/a.parquet",
]
LATE = "year=7/late.parquet"


def empty_bytes():
    schema = pa.schema([("payload", pa.int32()), ("number", pa.int32())])
    sink = pa.BufferOutputStream()
    with pq.ParquetWriter(sink, schema, version="2.6", compression="NONE",
                          use_dictionary=False, store_schema=False):
        pass
    produced = sink.getvalue().to_pybytes()
    assert sha256(produced).hexdigest() == EMPTY_SHA256
    assert produced == (DATA / "hive-flat-int32-query/empty.parquet").read_bytes()
    empty = pq.ParquetFile(pa.BufferReader(produced))
    assert empty.num_row_groups == empty.metadata.num_rows == 0
    return produced


def full_rows(root, listing):
    dataset = ds.dataset(
        [str(root / name) for name in sorted(listing)],
        format="parquet", partitioning=ds.HivePartitioning(pa.schema([("year", pa.int32())])),
        partition_base_dir=str(root),
    )
    seen = []
    rows = []
    for fragment in dataset.get_fragments():
        name = Path(fragment.path).relative_to(root).as_posix()
        year = ds.get_partition_keys(fragment.partition_expression)["year"]
        seen.append(name)
        file = pq.ParquetFile(fragment.path)
        for group in range(file.num_row_groups):
            try:
                table = file.read_row_group(group, use_threads=False)
            except (OSError, pa.ArrowInvalid):
                assert name == LATE and group == 3
                assert seen == sorted(listing)[:len(seen)]
                return rows, (name, group)
            if year is not None and year >= 7:
                mask = pc.less(table["number"], pa.scalar(0, pa.int32()))
                rows.extend((year, value, year) for value in pc.filter(table["payload"], mask).to_pylist())
    assert seen == sorted(listing)
    return rows, None


def main(lean_output):
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    nullable = (DATA / "parquet-int32-row-group-pruning/nullable.parquet").read_bytes()
    assert sha256(nullable).hexdigest() == NULLABLE_SHA256
    original = pq.ParquetFile(pa.BufferReader(nullable))
    assert original.read_row_group(2)["number"].null_count == 3
    assert original.metadata.row_group(3).column(0).data_page_offset == 352
    assert nullable[352] == 0x15
    assert nullable[666] == 7
    late = nullable[:352] + b"\x00" + nullable[353:]

    with TemporaryDirectory() as directory:
        root = Path(directory)
        special = {"year=7/empty.parquet": empty_bytes(), LATE: late}
        for name in set(LISTING + [LATE]):
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(special.get(name, nullable))
        clean_rows, clean_error = full_rows(root, LISTING)
        late_rows, late_error = full_rows(root, LISTING + [LATE])
    assert len(clean_rows) == 12 and clean_error is None
    assert len(late_rows) == 10 and late_error == (LATE, 3)

    expected = ["\t".join(["hive-query", label, *map(str, row)])
                for label, rows in [("clean", clean_rows), ("late", late_rows)] for row in rows]
    actual = [line for line in Path(lean_output).read_text().splitlines() if line.startswith("hive-query\t")]
    assert actual == expected
    print("PyArrow matched the 12 clean rows and 10 late-prefix rows, repeats, the zero-row file, and the group 3 fault.")


if __name__ == "__main__":
    main(sys.argv[1])
