"""Replay SQLite result observations across native Lean and independent PyArrow Parquet."""

from hashlib import sha256
from pathlib import Path
import platform
import sqlite3
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


ROOT = Path(__file__).resolve().parents[3]
RUNNER = ROOT / ".lake/build/bin/sqlite-result-parquet-regression"
VERSIONS = ("CPython", "3.13.5", "3.46.1", "26.0.1", "26.0.1")
PINS = {
    "int-first": "20562ab7062fafb9c515afdb1fe11a4bccff36911f674c5aedd08c69a9475a70",
    "blob-first": "1fb497d9891cc29bdc521822edc074966faaf73c1a770581adddbb830083c40e",
    "extra": "16ee6fb43cad6c1758bb22cff2711cf9427ac6e020cfb85e6c1eb9b08a63a6a9",
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sqlite_result():
    blob = bytes([0, 255, 128, 10])
    rows = [(-2**31, None), (0, b""), (2**31 - 1, blob), (None, b"N"),
            (None, None), (2**31 - 1, blob)]
    with sqlite3.connect(":memory:") as db:
        db.execute("CREATE TABLE fixture (ordinal INTEGER PRIMARY KEY, i INTEGER, b BLOB)")
        db.executemany("INSERT INTO fixture VALUES (?, ?, ?)",
                       [(i, *row) for i, row in reversed(list(enumerate(rows)))])
        cursor = db.execute('SELECT i AS "序号", b AS payload FROM fixture ORDER BY ordinal')
        names = [column[0] for column in cursor.description]
        result = cursor.fetchall()
    require(result == rows, "Unexpected SQLite storage observations")
    return pa.Table.from_arrays(list(zip(*result)), schema=pa.schema([
        pa.field(names[0], pa.int32(), nullable=True), pa.field(names[1], pa.binary(), nullable=True),
    ]))


def produce(path, table, page_version, group_size):
    pq.write_table(table, path, version="2.6", data_page_version=page_version,
                   compression="NONE", use_dictionary=False, write_statistics=False,
                   store_schema=False, row_group_size=group_size)


def observation(path, expected, group_sizes):
    with pq.ParquetFile(path) as file:
        require(file.schema_arrow.equals(expected.schema), f"{path.name}: ordered schema differs")
        require([file.metadata.row_group(i).num_rows for i in range(file.num_row_groups)] == group_sizes,
                f"{path.name}: row group sizes differ")
        require(file.read().equals(expected), f"{path.name}: ordered rows differ")
        for i in range(file.num_row_groups):
            for j in range(expected.num_columns):
                chunk = file.metadata.row_group(i).column(j)
                kind = "BYTE_ARRAY" if pa.types.is_binary(expected.schema[j].type) else "INT32"
                require(chunk.path_in_schema == expected.schema[j].name and chunk.physical_type == kind
                        and chunk.compression == "UNCOMPRESSED" and set(chunk.encodings) <= {"PLAIN", "RLE"},
                        f"{path.name}: unexpected physical column at group {i}, position {j}")


def check_pin(path):
    digest = sha256(path.read_bytes()).hexdigest()
    require(digest == PINS[path.stem], f"{path.name}: producer digest differs ({digest})")
    print(f"{digest}  {path.name}")


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version,
              pa.__version__, pa.cpp_build_info.version)
    require(actual == VERSIONS, f"Use the pinned oracle {VERSIONS}, found {actual}")
    source = sqlite_result()
    with tempfile.TemporaryDirectory() as scratch:
        folder = Path(scratch)
        for name, expected, version, size in (
            ("int-first", source, "1.0", 3),
            ("blob-first", source.select([1, 0]), "2.0", 2),
        ):
            incoming = folder / f"{name}.parquet"
            outgoing = folder / f"{name}.lean.parquet"
            produce(incoming, expected, version, size)
            check_pin(incoming)
            observation(incoming, expected, [size] * (expected.num_rows // size))
            subprocess.run([RUNNER, name, incoming, outgoing], check=True)
            observation(outgoing, expected, [expected.num_rows])
        extra = folder / "extra.parquet"
        produce(extra, source.append_column("surplus", pa.array(range(source.num_rows), pa.int32())), "2.0", 2)
        check_pin(extra)
        subprocess.run([RUNNER, "extra", extra], check=True)
    print("SQLite/PyArrow verified both ordered Parquet observations and the extra-leaf refusal")


if __name__ == "__main__":
    main()
