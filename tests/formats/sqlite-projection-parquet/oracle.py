"""Compare checked Lean table projection with a pinned independent SQLite query."""

from hashlib import sha256
import json
from pathlib import Path
import platform
import sqlite3
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


ROOT = Path(__file__).resolve().parents[3]
RUNNER = ROOT / ".lake/build/bin/sqlite-projection-parquet-regression"
VERSIONS = ("CPython", "3.13.5", "3.46.1", "26.0.1", "26.0.1")
QUERY_SHA256 = "c5003f298c0148714073177d3c832de3f456b5e15952e44755cd841a4a4399b7"
QUERY = "SELECT payload, n FROM fixture ORDER BY seq"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sqlite_query():
    multibyte = "雪🙂e\u0301"
    values = [(41, 10, -2**31, None), (-5, 20, 0, ""), (29, 30, 2**31 - 1, "雪\0🙂"),
              (2, 40, 9, "café,'\n雪"), (77, 50, 17, multibyte), (3, 60, 17, multibyte)]
    with sqlite3.connect(":memory:") as db:
        db.execute("CREATE TABLE fixture (pk INT PRIMARY KEY, seq INTEGER NOT NULL, "
                   "n INTEGER NOT NULL, payload TEXT, outside BLOB)")
        db.executemany("INSERT INTO fixture (rowid, pk, seq, n, payload, outside) VALUES (?, ?, ?, ?, ?, ?)",
                       [(row[0], *row, b"\xc3\xa9") for row in reversed(values)])
        cursor = db.execute(QUERY)
        names = [column[0] for column in cursor.description]
        rows = cursor.fetchall()
        columns = {name: (kind, not not_null) for _, name, kind, not_null, _, _ in db.execute(
            "PRAGMA table_info(fixture)")}
        diagnostics = db.execute("SELECT pk, typeof(payload), typeof(n), hex(CAST(payload AS BLOB)) "
                                 "FROM fixture ORDER BY seq").fetchall()
    require(names == ["payload", "n"] and rows == [(s, n) for _, _, n, s in values],
            "SQLite query fields or rows differ")
    require(diagnostics == [(pk, "null" if s is None else "text", "integer",
                             "" if s is None else s.encode("utf-8").hex().upper())
                            for pk, _, _, s in values], "SQLite storage classes or octets differ")
    require(diagnostics[2][3] == "E99BAA00F09F9982", "SQLite TEXT was truncated at NUL")
    require(rows[-2] == rows[-1], "SQLite projection lost duplicate rows")
    signature = [(name, *columns[name]) for name in names]
    require(signature == [("payload", "TEXT", True), ("n", "INTEGER", False)],
            "SQLite required/nullable declarations differ")
    return signature, rows, diagnostics


def canonical_observation(signature, rows, diagnostics):
    return json.dumps([signature, rows, diagnostics], ensure_ascii=True, separators=(",", ":")).encode("ascii")


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version,
              pa.__version__, pa.cpp_build_info.version)
    require(actual == VERSIONS, f"Use the pinned oracle {VERSIONS}, found {actual}")
    signature, rows, diagnostics = sqlite_query()
    digest = sha256(canonical_observation(signature, rows, diagnostics)).hexdigest()
    require(digest == QUERY_SHA256, f"SQLite query fixture digest differs ({digest})")
    expected = pa.Table.from_arrays(list(zip(*rows)), schema=pa.schema([
        pa.field(name, pa.string() if kind == "TEXT" else pa.int32(), nullable=nullable)
        for name, kind, nullable in signature
    ]))
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(scratch) / "lean.parquet"
        subprocess.run([RUNNER, path], check=True)
        with pq.ParquetFile(path) as file:
            require(file.schema_arrow.equals(expected.schema), "Parquet field order or nullability differs")
            require(file.read().equals(expected), "Parquet rows disagree with the ordered SQLite query")
            require(file.num_row_groups == 1, "Expected the writer's single group")
            text = file.schema.column(0)
            require(text.physical_type == "BYTE_ARRAY" and str(text.logical_type) == "String"
                    and text.converted_type == "UTF8", "Missing Parquet STRING/UTF8 annotation")
    print(f"SQLite query and Lean Parquet observations agree ({digest})")


if __name__ == "__main__":
    main()
