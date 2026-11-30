"""Compare SQLite's ordered UTF-8 storage rows with independent Arrow and TSV producers."""

import csv
from hashlib import sha256
import io
from pathlib import Path
import platform
import sqlite3
import subprocess
import tempfile

import pyarrow as pa


ROOT = Path(__file__).resolve().parents[3]
RUNNER = ROOT / ".lake/build/bin/sqlite-result-text-regression"
VERSIONS = ("CPython", "3.13.5", "3.46.1", "26.0.1", "26.0.1")
PINS = {
    "int-first": "828f999dbdaac0702917ac9b3564b30ef37b7005673d28159228021030b188bd",
    "text-first": "63fee6bac77a08e81882401359599039486d1a46d4bc3fbadf3932e8e7171fdd",
    "tsv": "4a6494100238eb19c63c1b2a8248bf93d702526a3053235c04dafd0f889877d3",
}
DIALECT = dict(delimiter="\t", quotechar="'", doublequote=True, strict=True)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sqlite_result():
    multibyte = "雪🙂e\u0301"
    nul_text = "雪\0🙂"
    source = [(-2**31, None), (0, ""), (2**31 - 1, nul_text), (None, "café,'\n雪"),
              (7, multibyte), (None, None), (7, multibyte)]
    with sqlite3.connect(":memory:") as db:
        db.execute("CREATE TABLE fixture (ordinal INTEGER PRIMARY KEY, i INTEGER, t TEXT)")
        db.executemany("INSERT INTO fixture VALUES (?, ?, ?)",
                       [(i, *row) for i, row in reversed(list(enumerate(source)))])
        cursor = db.execute('SELECT i AS id, t AS "名\'前", typeof(t), CAST(t AS BLOB) '
                            'FROM fixture ORDER BY ordinal')
        names = [column[0] for column in cursor.description[:2]]
        result = cursor.fetchall()
        malformed = db.execute("SELECT typeof(CAST(x'C0AF' AS TEXT)), "
                               "CAST(CAST(x'C0AF' AS TEXT) AS BLOB)").fetchone()
    require(malformed == ("text", b"\xc0\xaf"), "Malformed SQLite TEXT fixture differs")
    require(result == [(i, s, "null" if s is None else "text", None if s is None else s.encode("utf-8"))
                       for i, s in source], "SQLite TEXT storage observations differ")
    require(result[2][3] == bytes.fromhex("e99baa00f09f9982"), "SQLite truncated the embedded NUL fixture")
    return names, [(i, s) for i, s, _, _ in result]


def arrow_file(path, names, rows, text_first):
    schema = pa.schema([pa.field(names[0], pa.int32(), nullable=True),
                        pa.field(names[1], pa.string(), nullable=True)])
    table = pa.Table.from_arrays(list(zip(*rows)), schema=schema)
    if text_first:
        table = table.select([1, 0])
    with pa.OSFile(str(path), "wb") as output, pa.ipc.new_stream(output, table.schema) as writer:
        for start, size in ((0, 2), (2, 0), (2, 5)):
            batch = pa.RecordBatch.from_arrays([column.slice(start, size).combine_chunks() for column in table.columns],
                                               schema=table.schema)
            writer.write_batch(batch)
    with pa.ipc.open_stream(path) as reader:
        require(reader.read_all().equals(table), f"{path.name}: PyArrow readback differs")


def tagged(value):
    return "N" if value is None else "T" + str(value)


def tsv_wire(names, rows):
    records = [names[::-1]] + [[tagged(s), tagged(i)] for i, s in rows if s is None or "\0" not in s]
    stream = io.StringIO(newline="")
    csv.writer(stream, **DIALECT, lineterminator="\n", quoting=csv.QUOTE_ALL).writerows(records)
    return stream.getvalue().encode("utf-8"), records


def check_pin(name, wire):
    digest = sha256(wire).hexdigest()
    require(digest == PINS[name], f"{name}: producer digest differs ({digest})")
    print(f"{digest}  {name}")


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version,
              pa.__version__, pa.cpp_build_info.version)
    require(actual == VERSIONS, f"Use the pinned oracle {VERSIONS}, found {actual}")
    names, rows = sqlite_result()
    with tempfile.TemporaryDirectory() as scratch:
        folder = Path(scratch)
        for name, text_first in (("int-first", False), ("text-first", True)):
            path = folder / f"{name}.arrow"
            arrow_file(path, names, rows, text_first)
            check_pin(name, path.read_bytes())
            subprocess.run([RUNNER, name, path], check=True)
        wire, records = tsv_wire(names, rows)
        check_pin("tsv", wire)
        source = folder / "python.tsv"
        target = folder / "lean.tsv"
        source.write_bytes(wire)
        subprocess.run([RUNNER, "tsv", source, target], check=True)
        result = target.read_bytes()
        require(result == wire, "Lean and CPython TSV writers disagree")
        require(list(csv.reader(io.StringIO(result.decode("utf-8"), newline=""), **DIALECT)) == records,
                "CPython TSV readback differs")
    print("SQLite/PyArrow Arrow observations and SQLite/CPython TSV observations passed")


if __name__ == "__main__":
    main()
