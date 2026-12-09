"""Reproduce the mixed V1 pin and check both columns' independent page cuts."""

from hashlib import sha256
from io import BytesIO
from importlib.metadata import version
from pathlib import Path
import argparse
import runpy
import struct

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq


ROOT = Path(__file__).resolve().parents[2]
PIN = ROOT / "data/parquet-mixed-row-window/mixed-v1.parquet"
NUMBERS = [None, -5, -2, 0, 3, None, 7, 8, None, None, None, None]
TEXT = ["α" * 24, "skip" * 12, None, "skip" * 12, None, "later",
        "雪" * 20, "last" * 12, "omit" * 12, None, "omit" * 12, "omit" * 12]


def produce():
    output = BytesIO()
    table = pa.table({"number": pa.array(NUMBERS, type=pa.int32()), "text": TEXT})
    pq.write_table(table, output, data_page_version="1.0", compression="NONE",
                   use_dictionary=False, write_page_index=True, write_statistics=True,
                   row_group_size=12, write_batch_size=2, max_rows_per_page=4, data_page_size=64)
    return output.getvalue()


def check(source):
    thrift = runpy.run_path(str(ROOT / "scripts/parquet-column-index/Oracle.py"))
    start = len(source) - 8 - struct.unpack("<I", source[-8:-4])[0]
    footer, consumed = thrift["parse"](source[start:-8], thrift["FOOTER"])
    assert consumed == len(source) - 8 - start
    [group] = footer[4]
    assert group[3] == 12
    expected = [[0, 4, 8, 12], [0, 2, 6, 8, 12]]
    for column, cuts in zip(group[1], expected, strict=True):
        entries = thrift["checked_span"](source, start, column[4], column[5], thrift["OFFSET_INDEX"])[1]
        assert [entry[3] for entry in entries] + [group[3]] == cuts
        for entry, first, stop in zip(entries, cuts[:-1], cuts[1:], strict=True):
            offset, length = entry[1], entry[2]
            header, size = thrift["parse"](source[offset:offset + length], thrift["PAGE"])
            assert header[1] == 0 and header[5] == {1: stop - first, 2: 0}
            assert size + header[3] == length
    number = group[1][0]
    bounds = thrift["checked_span"](source, start, number[6], number[7], thrift["COLUMN_INDEX"])
    assert bounds[1] == [False, False, True]
    assert [struct.unpack("<i", word)[0] for word in bounds[3][:2]] == [0, 8]

    table = pq.ParquetFile(BytesIO(source)).read_row_group(0)
    assert table.to_pydict() == {"number": NUMBERS, "text": TEXT}
    retained = table.slice(4, 4).select(["text", "number"])
    assert retained.to_pydict() == {"text": TEXT[4:8], "number": NUMBERS[4:8]}
    filtered = retained.filter(pc.greater(retained["number"], 0)).select(["text"])
    reference = table.filter(pc.greater(table["number"], 0)).select(["text"])
    assert filtered.equals(reference)
    assert filtered.column(0).to_pylist() == [None, "雪" * 20, "last" * 12]
    print(f"{sha256(source).hexdigest()}  {PIN.name}")
    print(f"Int32 and UTF-8 page cuts: {expected}. Retained [4, 8) crosses the UTF-8 cut at 6.")
    print("PyArrow readback agrees on retained rows and ordered nullable filter/project.")

    # Corrupt the first value in the last UTF-8 page [8,12). Keep all headers,
    # lengths and index bytes, and independently validate the resulting text.
    text = group[1][1]
    entries = thrift["checked_span"](source, start, text[4], text[5], thrift["OFFSET_INDEX"])[1]
    offset, length, first = (entries[-1][tag] for tag in (1, 2, 3))
    _, size = thrift["parse"](source[offset:offset + length], thrift["PAGE"])
    body = offset + size
    definitions = struct.unpack_from("<I", source, body)[0]
    first_text = body + 4 + definitions + 4
    assert first == 8 and first_text == 482 and source[first_text] == ord("o")
    corrupt = source[:first_text] + b"\xff" + source[first_text + 1:]
    try:
        pq.ParquetFile(BytesIO(corrupt)).read_row_group(0).validate(full=True)
    except pa.ArrowInvalid as error:
        assert "Invalid UTF8 sequence at string index 8" in str(error)
    else:
        raise AssertionError("invalid UTF-8 accepted in the omitted page")
    print("PyArrow validation rejects the localized UTF-8 corruption at original slot 8.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the reproduced fixture")
    args = parser.parse_args()
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    generated = produce()
    if args.write:
        PIN.write_bytes(generated)
    assert PIN.read_bytes() == generated
    check(generated)
