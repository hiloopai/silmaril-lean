"""Read Lean-emitted INT64 delta bytes in labeled PyArrow TIMESTAMP carriers."""

import hashlib
from importlib.metadata import version
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq
from thrift.Thrift import TType

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DELTA = runpy.run_path(str(HERE.parent / "parquet-timestamp-delta-oracle/check.py"))
THRIFT, MIXED, FRAMES = (DELTA[name] for name in ("THRIFT", "MIXED", "FRAMES"))
LOWEST = -(2**63)
PINS = {
    "ms-local-required": "b8d68a17febcbef1c6ad51891b6ed741248fac0079d8e798b91e485f60be591d",
    "ms-utc-optional": "2231db37136149ad660efc049e038172c13543003a1a4c99cfae9587b923dc9c",
    "us-local-optional": "c1249da40e83cbf39327a810d9d9b2b30eaf67856a341fe6abadb9f435df9bfb",
    "us-utc-required": "b76f81abea51590f3d2e6033e5dcf15cc9ae8e85a0ea48fbe4ec398df28868a8",
    "ns-local-required": "5886058ee2443225fe09e9247702a2160f327c82720af50c66bcd8f7a77d96b5",
    "ns-utc-optional": "5886058ee2443225fe09e9247702a2160f327c82720af50c66bcd8f7a77d96b5",
}


def cases():
    pattern = [(i % 13) * 11 - 137 - i for i in range(270)]
    return {
        "ms-local-required": ("ms", None, False, pattern),
        "ms-utc-optional": ("ms", "UTC", True, [-1001, None, -3, -7, 0, 101]),
        "us-local-optional": ("us", None, True, [None] * 9),
        "us-utc-required": ("us", "UTC", False, [-1234567]),
        "ns-local-required": ("ns", None, False, [0, LOWEST, -1]),
        "ns-utc-optional": ("ns", "UTC", True, [0, None, LOWEST, -1]),
    }


def seed_file(field, ticks):
    schema = pa.schema([field])
    sink = pa.BufferOutputStream()
    table = pa.Table.from_arrays([pa.array(ticks, type=pa.int64()).view(field.type)], schema=schema)
    pq.write_table(table, sink, version="2.6", data_page_version="1.0", store_schema=False,
                   compression="NONE", use_dictionary=False, write_statistics=False,
                   column_encoding="DELTA_BINARY_PACKED")
    return sink.getvalue().to_pybytes()


def inspect(wire, field, ticks):
    footer = MIXED["metadata"](wire)
    root, leaf = THRIFT["list_field"](footer, 2)
    assert root[5] == (TType.I32, 1) and leaf[1] == (TType.I32, 2)
    assert leaf[3] == (TType.I32, int(field.nullable)) and leaf[4] == (TType.STRING, b"ticks")
    timestamp = leaf[10][1][8][1]
    assert timestamp[1] == (TType.BOOL, field.type.tz == "UTC")
    unit = {"ms": 1, "us": 2, "ns": 3}[field.type.unit]
    assert timestamp[2][1] == {unit: (TType.STRUCT, {})}
    (group,) = THRIFT["list_field"](footer, 4)
    column = THRIFT["column_metadata"](footer, 0, 0)
    assert column[1] == (TType.I32, 2) and column[4] == (TType.I32, 0)
    assert set(THRIFT["list_field"](column, 2)) == {3, 5} and 11 not in column
    start, stop = MIXED["column_extent"](column)
    footer_size, = struct.unpack_from("<I", wire, len(wire) - 8)
    assert start == 4 and stop == len(wire) - 8 - footer_size
    (offset, header, body_start, body), = FRAMES(wire, start, stop)
    assert offset == start and body_start + len(body) == stop
    assert header[1] == (TType.I32, 0) and header[2][1] == header[3][1] == len(body)
    assert 4 not in header
    page = header[5][1]
    assert [page[i][1] for i in range(1, 5)] == [len(ticks), 5, 3, 3]
    split = 0
    if field.nullable:
        split = 4 + struct.unpack_from("<I", body)[0]
        assert DELTA["HYBRID"](body[4:split], 1, len(ticks)) == [int(t is not None) for t in ticks]
    parquet = pq.ParquetFile(pa.BufferReader(wire))
    assert parquet.num_row_groups == 1 and parquet.schema_arrow.field(0).equals(field)
    assert parquet.read_row_group(0).column(0).combine_chunks().view(pa.int64()).to_pylist() == ticks
    return footer, group, column, header, body[:split], body[split:]


def replace_values(seed, field, ticks, payload):
    footer, group, column, header, levels, _ = inspect(seed, field, ticks)
    body = levels + payload
    header[2] = header[3] = (TType.I32, len(body))
    page = THRIFT["encode"](header) + body
    group[2] = column[6] = column[7] = (TType.I64, len(page))
    if 6 in group:
        group[6] = (TType.I64, len(page))
    footer[6] = (TType.STRING, b"PyArrow seed with Lean INT64 delta payload")
    metadata = THRIFT["encode"](footer)
    return b"PAR1" + page + metadata + struct.pack("<I", len(metadata)) + b"PAR1"


def main():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert version("thrift") == "0.25.0"
    with tempfile.TemporaryDirectory(prefix="int64-delta-writer-") as temp:
        inputs = []
        for name, (_, _, _, ticks) in cases().items():
            path = Path(temp) / name
            path.write_bytes(b"".join(struct.pack("<q", tick) for tick in ticks if tick is not None))
            inputs.append(str(path))
        subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
                        "-DwarningAsError=true", "--run", str(HERE / "Emit.lean"), *inputs],
                       cwd=ROOT, check=True)
        for name, (unit, timezone, nullable, ticks) in cases().items():
            raw = (Path(temp) / f"{name}.delta").read_bytes()
            values = [tick for tick in ticks if tick is not None]
            assert DELTA["decode_delta"](raw, len(values)) == (values, set())
            field = pa.field("ticks", pa.timestamp(unit, timezone), nullable=nullable)
            carrier = replace_values(seed_file(field, ticks), field, ticks, raw)
            assert inspect(carrier, field, ticks)[-1] == raw
            digest = hashlib.sha256(raw).hexdigest()
            assert digest == PINS[name]
            print(f"{name}: {len(raw)} Lean bytes, SHA-256 {digest}, exact PyArrow ticks")


if __name__ == "__main__":
    main()
