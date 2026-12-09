"""Independently check the pinned one-column page-pruning query fixtures."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path
import runpy

import pyarrow.compute as pc


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SIGNED = runpy.run_path(str(HERE / "Oracle.py"))
PA, PQ = SIGNED["pa"], SIGNED["pq"]


def read_group(source):
    return PQ.ParquetFile(BytesIO(source)).read_row_group(0, columns=["number"]).column(0)


def filtered(values, threshold):
    return pc.filter(values, pc.greater(values, PA.scalar(threshold, PA.int32()))).to_pylist()


def check_indexed(source, label):
    _, positions, bounds = SIGNED["signed_claims"](source, 0)
    values = read_group(source)
    starts = [entry[3] for entry in positions]
    assert starts == [0, 4, 8] and len(values) == 12
    assert values.null_count == 6

    for threshold, wanted_pages, wanted_rows in [
        (10, [(2, 8, 12)], [2147483647]),
        (2, [(0, 0, 4), (2, 8, 12)], [3, 7, 2147483647]),
    ]:
        pages = [(i, first, stop) for i, (first, stop, bound) in
                 enumerate(zip(starts, starts[1:] + [len(values)], bounds, strict=True))
                 if bound is not None and threshold < bound[1]]
        retained = [row for _, first, stop in pages for row in
                    filtered(values.slice(first, stop - first), threshold)]
        assert pages == wanted_pages
        assert retained == wanted_rows == filtered(values, threshold)
        print(f"{label} number > {threshold}: windows {pages}, rows {retained}")


def main():
    assert PA.__version__ == PA.cpp_build_info.version == "26.0.1"
    v1 = (ROOT / "data/parquet-column-index/column-index.parquet").read_bytes()
    v2 = (ROOT / "data/parquet-column-index/column-index-v2.parquet").read_bytes()
    assert sha256(v1).hexdigest() == SIGNED["oracle"]["FIXTURE_SHA256"]
    assert sha256(v2).hexdigest() == SIGNED["V2_SHA256"]
    check_indexed(v1, "V1")
    check_indexed(v2, "V2")

    false = SIGNED["patch"](v1, (312, 3, 2))
    assert SIGNED["compare"](false, 0) == (True, True, False, True, True)
    _, _, bounds = SIGNED["signed_claims"](false, 0)
    assert bounds[0][1] == 2 and filtered(read_group(false).slice(0, 4), 2) == [3]
    absent = (ROOT / "data/parquet-offset-index/v1-no-index.parquet").read_bytes()
    assert sha256(absent).hexdigest() == "7b1053e77957f849fd6c72fbfb9e8260037ae20dfa2d0d550b3b97f7014ba915"
    _, metadata = SIGNED["footer"](absent)
    [column] = metadata[4][0][1]
    assert 6 not in column and 7 not in column
    assert len(read_group(absent)) > 0
    print("Pinned PyArrow/Thrift controls confirm a readable absent index and an excluding false bound")


if __name__ == "__main__":
    main()
