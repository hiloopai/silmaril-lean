"""Reproduce and independently read the Parquet companion to typed dictionary IPC."""

import argparse
import hashlib
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.ipc as ipc
import pyarrow.parquet as pq


FIXTURES = Path(__file__).resolve().parents[2] / "tests/formats/arrow-ipc/dictionary"
IPC = FIXTURES / "mixed-dictionary-value-replacements-advertised.arrows"
PARQUET = FIXTURES / "mixed-dictionary-logical-events.parquet"
IPC_SHA256 = "c31fafd5388c826d1c7113fb0c1695c37d612550ab8da31a9b5c85e2b64fbb74"
PARQUET_SHA256 = "470a27ab6a7bc7c7782d4a60744646ba55fc704a9e47a70a68a10925e1b1ca5e"


def positive_amount(table):
    mask = pc.greater(table["amount"], pa.scalar(0, type=pa.int32()))
    selected = table.filter(mask, null_selection_behavior="drop")
    return [[row["name"], row["label"], row["name"]] for row in selected.to_pylist()]


def check_pruning(source, readback, parquet):
    bounds = [parquet.metadata.row_group(group).column(1).statistics for group in range(3)]
    assert [(stat.min, stat.max, stat.null_count) for stat in bounds] == [
        (7, 7, 2), (-2147483648, 2147483647, 1), (-7, 2147483647, 3),
    ]
    selected = readback.filter(pc.less(readback["amount"], pa.scalar(0, pa.int32())),
                               null_selection_behavior="drop")
    assert [[row["name"], row["label"], row["name"]] for row in selected.to_pylist()] == [
        [None, "old", None], [None, "next", None],
    ]
    assert source[1461:1476] == bytes.fromhex("28 04 ff ff ff 7f 18 04 f9 ff ff ff 11 11 00")
    inexact = source[:1473] + bytes([0x12]) + source[1474:]
    assert pq.read_table(pa.BufferReader(inexact)).equals(readback)

    assert source[870:885] == bytes.fromhex("28 04 07 00 00 00 18 04 07 00 00 00 11 11 00")
    altered = bytearray(source)
    altered[872] = altered[878] = 8
    misleading = pq.ParquetFile(pa.BufferReader(bytes(altered)))
    claim = misleading.metadata.row_group(0).column(1).statistics
    assert (claim.min, claim.max) == (8, 8)
    assert misleading.read().equals(readback)

    assert parquet.metadata.row_group(0).column(0).data_page_offset == 4
    assert source[4] == 0x15
    damaged = pq.ParquetFile(pa.BufferReader(source[:4] + b"\x00" + source[5:]))
    try:
        damaged.read_row_group(0, columns=["label"])
    except OSError as error:
        assert "Deserializing page header failed" in str(error), error
    else:
        raise AssertionError("expected the damaged UTF-8 page to fail")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_version == "26.0.1"
    original = IPC.read_bytes()
    assert hashlib.sha256(original).hexdigest() == IPC_SHA256
    with ipc.open_stream(original) as reader:
        schema = pa.schema([
            ("label", pa.string()), ("amount", pa.int32()),
            ("count", pa.int32()), ("name", pa.string()),
        ])
        batches = list(reader)
        assert reader.schema.names == schema.names
        assert reader.schema[3].nullable is False
    assert [batch.num_rows for batch in batches] == [4, 2, 2, 2, 1]
    assert batches[0][1].indices.to_pylist() == [2, 1, None, 0]
    assert batches[0][1].to_pylist() == [7, None, None, -2147483648]
    assert batches[0][3].indices[0].as_py() == 1 and batches[0][3][0].as_py() is None

    # Use the independently decoded expanded values as Parquet cells. The
    # Parquet writer supplies new group cuts and ordinary V1 PLAIN pages.
    rows = [row for batch in batches for row in batch.to_pylist()]
    logical = pa.Table.from_pylist(rows, schema=schema)
    output = pa.BufferOutputStream()
    sizes = [3, 3, 5]
    with pq.ParquetWriter(
        output, schema, compression="NONE", use_dictionary=False,
        data_page_version="1.0", store_schema=False,
    ) as writer:
        start = 0
        for size in sizes:
            writer.write_table(logical.slice(start, size))
            start += size
        assert start == len(rows)
    generated = output.getvalue().to_pybytes()
    digest = hashlib.sha256(generated).hexdigest()
    assert digest == PARQUET_SHA256, digest
    if args.regenerate:
        PARQUET.write_bytes(generated)
    assert PARQUET.read_bytes() == generated
    parquet = pq.ParquetFile(PARQUET)
    assert parquet.schema_arrow == schema
    assert [parquet.metadata.row_group(i).num_rows for i in range(parquet.num_row_groups)] == sizes
    readback = parquet.read()
    assert readback.to_pylist() == rows
    assert positive_amount(logical) == positive_amount(readback) == [
        [None, "α", None], ["old", None, "old"], [None, "", None],
    ]
    selection = [3, 1, 0, 3]
    columns = [schema.names[i] for i in selection]
    physical = parquet.read(columns=list(dict.fromkeys(columns))).to_pylist()
    assert [[row[name] for name in columns] for row in physical] == [
        [row[name] for name in columns] for row in rows
    ]
    check_pruning(generated, readback, parquet)
    print(f"PyArrow {pa.__version__}: equal expanded rows at IPC cuts [4, 2, 2, 2, 1] "
          f"and Parquet cuts {sizes}, including mixed bounds and nullable amount filters ({digest})")


if __name__ == "__main__":
    main()
