"""Compare the Lean query output with full PyArrow group reads in Hive path order."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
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
UNUSABLE = "year=7/unusable.parquet"
MISLEADING = "year=7/misleading.parquet"
REJECTED = "year=2/rejected.parquet"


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


def full_rows(root, listing, fault=None, compare=pc.less, literal=0):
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
                assert (name, group) == fault
                assert seen == sorted(listing)[:len(seen)]
                return rows, (name, group)
            if year is not None and year >= 7:
                mask = compare(table["number"], pa.scalar(literal, pa.int32()))
                rows.extend((year, value, year) for value in pc.filter(table["payload"], mask).to_pylist())
    assert seen == sorted(listing)
    return rows, None


def replace(source, offset, byte):
    return source[:offset] + bytes([byte]) + source[offset + 1:]


def main(lean_output, prepared=False):
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    nullable = (DATA / "parquet-int32-row-group-pruning/nullable.parquet").read_bytes()
    assert sha256(nullable).hexdigest() == NULLABLE_SHA256
    original = pq.ParquetFile(pa.BufferReader(nullable))
    assert original.read_row_group(2)["number"].null_count == 3
    assert original.metadata.row_group(2).column(0).data_page_offset == 260
    assert original.metadata.row_group(3).column(0).data_page_offset == 352
    assert nullable[260] == nullable[352] == 0x15
    assert nullable[666] == 7
    misleading = replace(nullable, 666, 8)
    altered = pq.ParquetFile(pa.BufferReader(misleading))
    assert altered.metadata.row_group(0).column(1).statistics.min == 8
    assert altered.read_row_group(0)["number"][0].as_py() == 7

    with TemporaryDirectory() as directory:
        root = Path(directory)
        special = {"year=7/empty.parquet": empty_bytes(), LATE: replace(nullable, 352, 0),
                   UNUSABLE: replace(nullable, 260, 0), MISLEADING: misleading}
        for name in set(LISTING) | special.keys():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(special.get(name, nullable))
        clean_rows, clean_error = full_rows(root, LISTING)
        late_rows, late_error = full_rows(root, LISTING + [LATE], fault=(LATE, 3))
        cases = [("clean", clean_rows), ("late", late_rows)]
        if prepared:
            greater, greater_error = full_rows(root, LISTING, compare=pc.greater)
            unusable, unusable_error = full_rows(root, LISTING + [UNUSABLE], fault=(UNUSABLE, 2))
            misleading_rows, misleading_error = full_rows(root, [MISLEADING], literal=8)
            (root / REJECTED).write_bytes(replace(nullable, 260, 0))
            rejected_late, rejected_error = full_rows(root, LISTING + [LATE], fault=(REJECTED, 2))
            (root / REJECTED).unlink()
            assert not (root / REJECTED).exists()
            unknown, prefix_error = full_rows(root, [path for path in LISTING if path < REJECTED])
            assert len(greater) == 9 and greater_error is None
            assert len(unusable) == 10 and unusable_error == (UNUSABLE, 2)
            assert len(misleading_rows) == 6 and misleading_error is None
            assert len(unknown) == len(rejected_late) == 8 and prefix_error is None
            assert rejected_error == (REJECTED, 2)
            cases = [("clean", clean_rows), ("unknown-clean", clean_rows), ("greater", greater),
                     ("late", late_rows), ("unusable", unusable), ("rejected-late", rejected_late),
                     ("misleading", misleading_rows), ("unknown", unknown)]
    assert len(clean_rows) == 12 and clean_error is None
    assert len(late_rows) == 10 and late_error == (LATE, 3)

    prefix = "hive-prepared" if prepared else "hive-query"
    expected = ["\t".join([prefix, label, *map(str, row)]) for label, rows in cases for row in rows]
    actual = [line for line in lean_output.read_text().splitlines() if line.startswith(prefix + "\t")]
    assert actual == expected
    print(f"PyArrow {pa.__version__} matched {len(expected)} ordered rows across {len(cases)} runs "
          "and confirmed the pinned snapshots and decode failures.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("lean_output", type=Path)
    parser.add_argument("--prepared", action="store_true")
    args = parser.parse_args()
    main(args.lean_output, args.prepared)
