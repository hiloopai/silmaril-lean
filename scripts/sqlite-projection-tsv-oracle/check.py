"""Compare stock TSV with the ordered SQLite query and checked Lean projection."""

import csv
from hashlib import sha256
import io
from pathlib import Path
import platform
import runpy
import sqlite3
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BASELINE = runpy.run_path(str(ROOT / "tests/formats/sqlite-projection-parquet/oracle.py"))
RUNNER = BASELINE["RUNNER"]
QUERY = BASELINE["QUERY"]
VERSIONS = ("CPython", "3.13.5", "3.46.1")
TSV_QUERY_SHA256 = "fe6a3b4c573b07af5a773bc6249dbb87560758f4d092656b352ac8529bf42893"
TSV_SHA256 = "bcf69d5a06c935b8c8149225eb883ce8e737f6d31f1441637f65a8f71cf942fe"
NUL_TSV_SHA256 = "8a3fda40e1111e47ce8fc5909d390369e1b8a4c9f45e44486921f838ab937d2f"
TSV_DIALECT = dict(delimiter="\t", quotechar='"', doublequote=True, strict=True)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def ordered_query(values):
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
    signature = [(name, *columns[name]) for name in names]
    require(signature == [("payload", "TEXT", True), ("n", "INTEGER", False)],
            "SQLite required/nullable declarations differ")
    return signature, rows, diagnostics


def sqlite_tsv_query():
    multibyte = "雪🙂e\u0301"
    values = [(41, 10, -2**31, None), (-5, 20, 0, ""), (29, 30, 2**31 - 1, "N"),
              (2, 40, 9, 'café\t"quoted"\r\n雪'), (77, 50, 17, multibyte),
              (3, 60, 17, multibyte), (26, 70, -1, "T")]
    return ordered_query(values)


def tsv_wire(signature, rows):
    output = io.StringIO(newline="")
    writer = csv.writer(output, **TSV_DIALECT, lineterminator="\r\n", quoting=csv.QUOTE_ALL)
    writer.writerow([name for name, _, _ in signature])
    writer.writerows([("N" if text is None else "T" + text, "T" + str(integer)) for text, integer in rows])
    return output.getvalue().encode("utf-8")


def read_tsv(data):
    records = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), **TSV_DIALECT)
    names = next(records)
    rows = []
    for text, integer in records:
        require(text == "N" or text.startswith("T"), "Invalid TEXT tag from Lean")
        require(integer.startswith("T"), "Invalid INTEGER tag from Lean")
        number = int(integer[1:])
        require(str(number) == integer[1:], "Noncanonical decimal from Lean")
        rows.append((None if text == "N" else text[1:], number))
    return names, rows


def check_tsv(folder, nul_rows):
    signature, rows, diagnostics = sqlite_tsv_query()
    observation = sha256(BASELINE["canonical_observation"](signature, rows, diagnostics)).hexdigest()
    wire = tsv_wire(signature, rows)
    nul_wire = tsv_wire(signature, nul_rows)
    require(observation == TSV_QUERY_SHA256, f"TSV query fixture digest differs ({observation})")
    require(sha256(wire).hexdigest() == TSV_SHA256, f"TSV wire digest differs ({sha256(wire).hexdigest()})")
    require(sha256(nul_wire).hexdigest() == NUL_TSV_SHA256, f"NUL TSV digest differs ({sha256(nul_wire).hexdigest()})")
    require(read_tsv(nul_wire) == (["payload", "n"], nul_rows), "CPython truncated the NUL control")
    source, nul_source, target = (folder / name for name in ("cpython.tsv", "cpython-nul.tsv", "lean.tsv"))
    source.write_bytes(wire)
    nul_source.write_bytes(nul_wire)
    subprocess.run([RUNNER, "tsv", source, nul_source, target], check=True)
    actual = target.read_bytes()
    require(actual == wire, "CPython and Lean TSV writers disagree")
    require(read_tsv(actual) == (["payload", "n"], rows), "CPython readback differs from ordered SQLite rows")
    print(f"SQLite query and Lean/CPython TSV agree ({observation}); "
          f"exact {len(wire)}-byte cap, one-under cap and NUL controls passed")


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version)
    require(actual == VERSIONS, f"Use pinned SQLite and CPython {VERSIONS}, found {actual}")
    _, nul_rows, _ = BASELINE["sqlite_query"]()
    with tempfile.TemporaryDirectory() as scratch:
        check_tsv(Path(scratch), nul_rows)


if __name__ == "__main__":
    main()
