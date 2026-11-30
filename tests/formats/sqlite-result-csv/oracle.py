"""Replay ordered SQLite storage rows through the CPython and native Lean TSV codecs."""

import csv
import hashlib
import io
from pathlib import Path
import platform
import sqlite3
import subprocess
import tempfile


# CPython v3.13.5 (6cb20a219a860eaf687b2d968b41c480c7461909) and SQLite 3.46.1.
VERSIONS = ("CPython", "3.13.5", "3.46.1")
WIRE_SHA256 = "f662dd6b7a4a2a450e37c3072636ae45bcffa11ce2d850ede177fe58a1d2e334"
DIALECT = dict(delimiter="\t", quotechar="'", doublequote=True, strict=True)
ROOT = Path(__file__).resolve().parents[3]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sqlite_result():
    blob = bytes([0, 255, 128, 9, 10, 39])
    rows = [(-2147483648, None), (0, b""), (2147483647, blob), (-1, b"N"),
            (None, None), (2147483647, blob)]
    with sqlite3.connect(":memory:") as db:
        db.execute("CREATE TABLE fixture (ordinal INTEGER PRIMARY KEY, i INTEGER, b BLOB)")
        db.executemany("INSERT INTO fixture VALUES (?, ?, ?)",
                       [(i, *row) for i, row in reversed(list(enumerate(rows)))])
        cursor = db.execute('SELECT b AS "包\'\t\n", i AS "序,号" FROM fixture ORDER BY ordinal')
        header = [column[0] for column in cursor.description]
        result = cursor.fetchall()
    require(result == [(b, i) for i, b in rows], "SQLite storage observations differ")
    return header, result


def tagged(value):
    if value is None:
        return "N"
    if isinstance(value, bytes):
        return "T" + value.hex().upper()
    return "T" + str(value)


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version)
    require(actual == VERSIONS, f"Use the pinned oracle {VERSIONS}, found {actual}")
    header, result = sqlite_result()
    records = [header] + [[tagged(b), tagged(i)] for b, i in result]
    stream = io.StringIO(newline="")
    csv.writer(stream, **DIALECT, lineterminator="\n", quoting=csv.QUOTE_ALL).writerows(records)
    wire = stream.getvalue().encode("utf-8")
    require(hashlib.sha256(wire).hexdigest() == WIRE_SHA256, "CPython fixture digest differs")
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "python.tsv"
        output = Path(folder) / "lean.tsv"
        source.write_bytes(wire)
        subprocess.run([ROOT / ".lake/build/bin/sqlite-result-csv-regression", source, output], check=True)
        actual_wire = output.read_bytes()
    require(actual_wire == wire, "Lean and CPython writers emitted different bytes")
    parsed_header, *body = csv.reader(io.StringIO(actual_wire.decode("utf-8"), newline=""), **DIALECT)
    restored = [(None if b == "N" else bytes.fromhex(b[1:]), None if i == "N" else int(i[1:]))
                for b, i in body]
    require(parsed_header == header and restored == result, "CPython readback changed the SQLite result")
    print(f"SQLite/CPython nondefault TSV oracle passed ({WIRE_SHA256})")


if __name__ == "__main__":
    main()
