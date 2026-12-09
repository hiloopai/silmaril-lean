"""Reproduce and inspect the ordered selective query's three-group pin."""

import argparse
from hashlib import sha256
from importlib.metadata import version
from io import BytesIO
from pathlib import Path
import runpy
import struct

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[2]
PIN = ROOT / "data/parquet-mixed-selective-groups/mixed-v1.parquet"
PIN_HASH = "206fba14d469135f1f1ea8f5816d909941232d90c127344198454aab1bd06861"
CORRUPT_OFFSET = 1112
BASE = runpy.run_path(str(ROOT / "scripts/parquet-mixed-row-window/Oracle.py"))
THRIFT = runpy.run_path(str(ROOT / "scripts/parquet-column-index/Oracle.py"))
NUMBERS = BASE["NUMBERS"]
TEXT = BASE["TEXT"]
GROUPS = [
    (NUMBERS, TEXT),
    ([None if n is None else -abs(n) for n in NUMBERS], TEXT),
    (NUMBERS, TEXT[:6] + ["雨" * 20, "tail" * 12] + TEXT[8:]),
]
CUTS = [[0, 4, 8, 12], [0, 2, 6, 8, 12]]
EXPECTED = [None, "雪" * 20, "last" * 12, None, "雨" * 20, "tail" * 12]


def produce():
    output = BytesIO()
    table = pa.table({"number": pa.array([n for ns, _ in GROUPS for n in ns], type=pa.int32()),
                      "text": [s for _, texts in GROUPS for s in texts]})
    pq.write_table(table, output, data_page_version="1.0", compression="NONE",
                   use_dictionary=False, write_page_index=True, write_statistics=True,
                   row_group_size=12, write_batch_size=2, max_rows_per_page=4, data_page_size=64)
    return output.getvalue()


def inspect(source):
    start = len(source) - 8 - struct.unpack("<I", source[-8:-4])[0]
    footer, consumed = THRIFT["parse"](source[start:-8], THRIFT["FOOTER"])
    assert consumed == len(source) - 8 - start
    assert len(footer[4]) == len(GROUPS)
    reader = pq.ParquetFile(BytesIO(source))
    results = []
    corrupt_offset = None
    for ordinal, (group, (ns, texts)) in enumerate(zip(footer[4], GROUPS, strict=True)):
        assert group[3] == 12
        for position, (column, cuts) in enumerate(zip(group[1], CUTS, strict=True)):
            entries = THRIFT["checked_span"](source, start, column[4], column[5], THRIFT["OFFSET_INDEX"])[1]
            assert [entry[3] for entry in entries] + [12] == cuts
            for entry, first, stop in zip(entries, cuts[:-1], cuts[1:], strict=True):
                offset, length = entry[1], entry[2]
                header, size = THRIFT["parse"](source[offset:offset + length], THRIFT["PAGE"])
                assert header[1] == 0 and header[5] == {1: stop - first, 2: 0}
                assert size + header[3] == length
                if ordinal == 1 and position == 1 and first == 8:
                    body = offset + size
                    definitions = struct.unpack_from("<I", source, body)[0]
                    corrupt_offset = body + 4 + definitions + 4
        number = group[1][0]
        bounds = THRIFT["checked_span"](source, start, number[6], number[7], THRIFT["COLUMN_INDEX"])
        kept = [(lo, hi) for lo, hi, all_null, bound in zip(
            CUTS[0][:-1], CUTS[0][1:], bounds[1], bounds[3], strict=True)
                if not all_null and struct.unpack("<i", bound)[0] > 0]
        assert kept == ([(4, 8)] if ordinal != 1 else [])
        table = reader.read_row_group(ordinal)
        assert table.to_pydict() == {"number": ns, "text": texts}
        clipped = pa.concat_tables([table.slice(lo, hi - lo) for lo, hi in kept]) if kept else table.slice(0, 0)
        selected = clipped.filter(pc.greater(clipped["number"], 0)).select(["text"])
        assert selected.equals(table.filter(pc.greater(table["number"], 0)).select(["text"]))
        results.append(selected)
    assert pa.concat_tables(results).column(0).to_pylist() == EXPECTED
    assert corrupt_offset is not None and source[corrupt_offset] == ord("o")
    damaged = source[:corrupt_offset] + b"\xff" + source[corrupt_offset + 1:]
    try:
        pq.ParquetFile(BytesIO(damaged)).read_row_group(1).validate(full=True)
    except pa.ArrowInvalid as error:
        assert "Invalid UTF8 sequence at string index 8" in str(error)
    else:
        raise AssertionError("middle group accepted invalid UTF-8")
    return corrupt_offset


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the reproduced fixture")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert version("thrift") == "0.25.0"
    wire = produce()
    digest = sha256(wire).hexdigest()
    assert digest == PIN_HASH
    if args.write:
        PIN.write_bytes(wire)
    assert PIN.read_bytes() == wire
    assert inspect(wire) == CORRUPT_OFFSET
    print(f"{digest}  {PIN.name} ({len(wire)} bytes)")
    print(f"Three footer groups, unequal cuts {CUTS}, retained [4, 8), empty, [4, 8).")
    print(f"Ordered nullable rows agree. PyArrow refused invalid UTF-8 in group 1 at byte {CORRUPT_OFFSET}.")


if __name__ == "__main__":
    main()
