"""Regenerate the three-leaf selective query pin and check its original spans."""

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
PIN = ROOT / "data/parquet-mixed-selective-leaves/mixed-v1.parquet"
BASE = runpy.run_path(str(ROOT / "scripts/parquet-mixed-selective-groups/Oracle.py"))
THRIFT = BASE["THRIFT"]
CUTS = BASE["CUTS"] + [[0, 4, 6, 10, 12]]
EXTRA = [
    ["a", None, "c", "d", "é" * 36, None, None, "g", "h", "i", "j", "k"],
    ["a", None, "c", "d", "λ" * 36, None, None, "g", "h", "i", "j", "k"],
    ["a", None, "c", "d", "語" * 30, None, None, "z", "h", "i", "j", "k"],
]


def produce():
    groups = BASE["GROUPS"]
    output = BytesIO()
    table = pa.table({
        "number": pa.array([n for ns, _ in groups for n in ns], type=pa.int32()),
        "text": [s for _, texts in groups for s in texts],
        "extra": [s for texts in EXTRA for s in texts],
    })
    pq.write_table(table, output, data_page_version="1.0", compression="NONE",
                   use_dictionary=False, write_page_index=True, write_statistics=True,
                   row_group_size=12, write_batch_size=2, max_rows_per_page=4, data_page_size=64)
    return output.getvalue()


def inspect(source):
    start = len(source) - 8 - struct.unpack("<I", source[-8:-4])[0]
    footer, consumed = THRIFT["parse"](source[start:-8], THRIFT["FOOTER"])
    assert consumed == len(source) - 8 - start
    reader = pq.ParquetFile(BytesIO(source))
    assert reader.num_row_groups == len(footer[4]) == len(EXTRA)
    assert reader.schema_arrow == pa.schema([("number", pa.int32()), ("text", pa.string()), ("extra", pa.string())])
    corrupt_at = None
    selected = []
    for ordinal, (group, (numbers, texts), extra) in enumerate(
        zip(footer[4], BASE["GROUPS"], EXTRA, strict=True)
    ):
        assert group[3] == 12
        for position, (column, cuts) in enumerate(zip(group[1], CUTS, strict=True)):
            index = THRIFT["checked_span"](source, start, column[4], column[5], THRIFT["OFFSET_INDEX"])
            entries = index[1]
            assert [entry[3] for entry in entries] + [12] == cuts
            assert entries[0][1] == reader.metadata.row_group(ordinal).column(position).data_page_offset
            assert sum(entry[2] for entry in entries) == reader.metadata.row_group(ordinal).column(position).total_compressed_size
            for entry, first, stop in zip(entries, cuts[:-1], cuts[1:], strict=True):
                offset, length = entry[1], entry[2]
                assert 4 <= offset < offset + length <= start
                header, size = THRIFT["parse"](source[offset:offset + length], THRIFT["PAGE"])
                assert header[1] == 0 and header[5] == {1: stop - first, 2: 0}
                assert size + header[3] == length
                if ordinal == 1 and position == 2 and first == 6:
                    body = offset + size
                    corrupt_at = body + 4 + struct.unpack_from("<I", source, body)[0] + 4
        number = group[1][0]
        bounds = THRIFT["checked_span"](source, start, number[6], number[7], THRIFT["COLUMN_INDEX"])
        kept = [(lo, hi) for lo, hi, all_null, bound in zip(
            CUTS[0][:-1], CUTS[0][1:], bounds[1], bounds[3], strict=True)
                if not all_null and struct.unpack("<i", bound)[0] > 0]
        assert kept == ([(4, 8)] if ordinal != 1 else [])
        table = reader.read_row_group(ordinal)
        assert table.to_pydict() == {"number": numbers, "text": texts, "extra": extra}
        clipped = pa.concat_tables([table.slice(lo, hi - lo) for lo, hi in kept]) if kept else table.slice(0, 0)
        query = clipped.filter(pc.greater(clipped["number"], 0)).select(["extra", "text"])
        assert query.equals(table.filter(pc.greater(table["number"], 0)).select(["extra", "text"]))
        selected.append(query)
    assert pa.concat_tables(selected).to_pydict() == {
        "extra": ["é" * 36, None, "g", "語" * 30, None, "z"], "text": BASE["EXPECTED"],
    }
    assert source[corrupt_at] == ord("g")
    damaged = source[:corrupt_at] + b"\xff" + source[corrupt_at + 1:]
    try:
        pq.ParquetFile(BytesIO(damaged)).read_row_group(1, columns=["extra"]).validate(full=True)
    except pa.ArrowInvalid as error:
        assert "Invalid UTF8 sequence at string index 7" in str(error)
    else:
        raise AssertionError("invalid UTF-8 in the excluded group was accepted")
    return corrupt_at


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert version("thrift") == "0.25.0"
    wire = produce()
    digest = sha256(wire).hexdigest()
    if args.write:
        PIN.write_bytes(wire)
    assert PIN.read_bytes() == wire
    corrupt_at = inspect(wire)
    print(f"{digest}  {PIN.name} ({len(wire)} bytes)")
    print(f"Three groups and independent cuts {CUTS}. Nullable projection order: extra, text.")
    print(f"PyArrow refused the damaged added leaf in excluded group 1 (byte {corrupt_at}).")


if __name__ == "__main__":
    main()
