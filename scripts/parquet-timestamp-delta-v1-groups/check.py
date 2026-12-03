"""Inspect actual Lean-emitted ordered modern TIMESTAMP delta files."""

from hashlib import sha256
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
SCALAR = runpy.run_path(str(HERE.parent / "parquet-int64-delta-writer/check.py"))
THRIFT, MIXED, FRAMES, DELTA = (SCALAR[key] for key in ("THRIFT", "MIXED", "FRAMES", "DELTA"))
MIN, MAX = -(2**63), 2**63 - 1
CASES = {
    "ms-local-required": ("ms", None, False, [[MIN, MIN + 1], [MAX], [-20, -18, 21]]),
    "ms-utc-optional": ("ms", "UTC", True, [[-1001, None, -12], [None, None], [2, None, 5]]),
    "us-local-optional": ("us", None, True, [[-987, None, -10], [0], [None, None, None]]),
    "us-utc-required": ("us", "UTC", False, [[-1234567], [-5332, -12], [123, 456]]),
    "ns-local-required": ("ns", None, False, [[0, MIN, -1], [MAX], [-100, 80]]),
    "ns-utc-optional": ("ns", "UTC", True, [[MIN, None, MIN + 1], [MAX], [None, None], [-20, 4]]),
}
PINS = {
    "ms-local-required": "3cbdc7162e6ee6cd517612e5ea7b8a12bc1701c82a4f99bb6f2a82147b1d2681",
    "ms-utc-optional": "d15777ffebfb3fd9e2a8e1f3f67661e7bf32a6a850e08d616692ac8cec63019c",
    "us-local-optional": "1dcbe305b5b10f6dd66ae6c9e80d072afc73b19576be6718b8f773c92e15dbdf",
    "us-utc-required": "ddf9d474499d863d4dc0c5291795b477c434f1dfa8d6d6a31600ecb7e435e7b0",
    "ns-local-required": "13f5f32bafb93259152d96089daa467fe162f09786eeef7d4c8e6a6980cbc2d3",
    "ns-utc-optional": "ccbb61e9f2bd8332d81869fcf8c4d4384cad3ad3e6cbface56eeb99df2e5a8d4",
}


def emit(directory):
    inputs = []
    for name, (unit, zone, nullable, groups) in CASES.items():
        path = directory / name
        rows = [",".join("null" if slot is None else str(slot) for slot in group) for group in groups]
        path.write_text("\n".join([unit, "utc" if zone else "local",
                                   "optional" if nullable else "required", *rows]))
        inputs.append(str(path))
    subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
                    "-DwarningAsError=true", "--run", str(HERE / "Emit.lean"), *inputs],
                   cwd=ROOT, check=True)


def inspect(wire, unit, zone, nullable, groups):
    assert wire[:4] == wire[-4:] == b"PAR1"
    footer_length, = struct.unpack_from("<I", wire, len(wire) - 8)
    footer_start = len(wire) - 8 - footer_length
    footer = MIXED["metadata"](wire)
    assert footer[3] == (TType.I64, sum(map(len, groups)))
    root, leaf = THRIFT["list_field"](footer, 2)
    assert root[5] == (TType.I32, 1) and leaf[1] == (TType.I32, 2)
    assert leaf[3] == (TType.I32, int(nullable)) and leaf[4] == (TType.STRING, b"ticks")
    timestamp = leaf[10][1][8][1]
    assert timestamp[1] == (TType.BOOL, zone == "UTC")
    tag = {"ms": 1, "us": 2, "ns": 3}[unit]
    assert timestamp[2][1] == {tag: (TType.STRUCT, {})}
    if unit == "ns":
        assert 6 not in leaf
    else:
        assert leaf[6] == (TType.I32, {"ms": 9, "us": 10}[unit])
    expected_field = pa.field("ticks", pa.timestamp(unit, zone), nullable=nullable)
    parquet = pq.ParquetFile(pa.BufferReader(wire))
    assert parquet.num_row_groups == len(groups) and parquet.schema_arrow.field(0).equals(expected_field)
    previous = 4
    wire_groups = THRIFT["list_field"](footer, 4)
    for index, (group, ticks) in enumerate(zip(wire_groups, groups, strict=True)):
        assert len(THRIFT["list_field"](group, 1)) == 1
        column = THRIFT["column_metadata"](footer, index, 0)
        start, stop = MIXED["column_extent"](column)
        assert column[9] == (TType.I64, previous) and not (set(column) & {10, 11, 12})
        assert start == previous < stop <= footer_start
        assert group[3] == column[5] == (TType.I64, len(ticks))
        assert column[6] == column[7] == group[2] == (TType.I64, stop - start)
        assert column[1] == (TType.I32, 2) and column[4] == (TType.I32, 0)
        assert THRIFT["list_field"](column, 2) == [5, 3]
        (offset, header, body_start, body), = FRAMES(wire, start, stop)
        assert offset == start and body_start + len(body) == stop
        assert set(header) == {1, 2, 3, 5}
        assert header[1] == (TType.I32, 0) and header[2][1] == header[3][1] == len(body)
        assert [header[5][1][i][1] for i in range(1, 5)] == [len(ticks), 5, 3, 3]
        split = 0
        if nullable:
            split = 4 + struct.unpack_from("<I", body)[0]
            assert split == 4 + 2 * len(ticks)
            assert body[4:split] == b"".join(bytes([2, slot is not None]) for slot in ticks)
        values = [slot for slot in ticks if slot is not None]
        assert DELTA["decode_delta"](body[split:], len(values)) == (values, set())
        assert parquet.read_row_group(index).column(0).combine_chunks().view(pa.int64()).to_pylist() == ticks
        previous = stop
    assert previous == footer_start
    assert parquet.read().column(0).combine_chunks().view(pa.int64()).to_pylist() == sum(groups, [])


def main():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert version("thrift") == "0.25.0"
    with tempfile.TemporaryDirectory(prefix="parquet-timestamp-delta-groups-") as temp:
        directory = Path(temp)
        emit(directory)
        for name, case in CASES.items():
            wire = (directory / f"{name}.parquet").read_bytes()
            inspect(wire, *case)
            digest = sha256(wire).hexdigest()
            assert digest == PINS[name]
            print(f"{name}: {len(case[3])} groups, {len(wire)} bytes, SHA-256 {digest}, PyArrow and Thrift passed")


if __name__ == "__main__":
    main()
