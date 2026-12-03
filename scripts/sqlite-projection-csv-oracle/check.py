"""Compare checked Lean CSV output with an ordered SQLite query and CPython CSV."""

import csv
from hashlib import sha256
import io
from pathlib import Path
import platform
import runpy
import sqlite3
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TSV = runpy.run_path(str(HERE.parent / "sqlite-projection-tsv-oracle/check.py"))
BASELINE = TSV["BASELINE"]
DIALECT = {**TSV["TSV_DIALECT"], "delimiter": ","}
PINS = {
    "query": "c666d64784497a4f3d27d7d7f3865ab36a3a37e51eb8777ee9a6e8324823464a",
    "wire": "1485916cc0ccac5bc39ef63cbb2da461bbeef75cdcafc8335ec71415d4a6ef27",
    "nul_wire": "e73be7ee1bc3c864e94b707a94fa6c39ff9f2b4c959669d0a72f194881908b5e",
}


def query():
    multibyte = "雪🙂e\u0301"
    values = [(41, 10, -2**31, None), (-5, 20, 0, ""), (29, 30, 2**31 - 1, "N"),
              (2, 40, 9, 'café,"quoted"\r\n雪'), (77, 50, 17, multibyte),
              (3, 60, 17, multibyte), (26, 70, -1, "T")]
    return TSV["ordered_query"](values)


def tagged_rows(signature, rows):
    return [[name for name, _, _ in signature]] + [
        ["N" if text is None else "T" + text, "T" + str(integer)] for text, integer in rows
    ]


def csv_wire(records):
    output = io.StringIO(newline="")
    csv.writer(output, **DIALECT, lineterminator="\r\n", quoting=csv.QUOTE_ALL).writerows(records)
    return output.getvalue().encode("utf-8")


def read_csv(wire):
    return list(csv.reader(io.StringIO(wire.decode("utf-8"), newline=""), **DIALECT))


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version)
    assert actual == TSV["VERSIONS"], actual
    signature, rows, diagnostics = query()
    nul_signature, nul_rows, _ = BASELINE["sqlite_query"]()
    records = tagged_rows(signature, rows)
    nul_records = tagged_rows(nul_signature, nul_rows)
    reference, nul_wire = csv_wire(records), csv_wire(nul_records)
    assert read_csv(nul_wire) == nul_records
    with tempfile.TemporaryDirectory(prefix="sqlite-projection-csv-") as temp:
        source, nul_source, target = (Path(temp) / name for name in ("cpython.csv", "nul.csv", "lean.csv"))
        source.write_bytes(reference)
        nul_source.write_bytes(nul_wire)
        subprocess.run([TSV["RUNNER"], "csv", source, nul_source, target], check=True)
        emitted = target.read_bytes()
    assert emitted == reference
    assert read_csv(emitted) == records
    hashes = {
        "query": sha256(BASELINE["canonical_observation"](signature, rows, diagnostics)).hexdigest(),
        "wire": sha256(emitted).hexdigest(),
        "nul_wire": sha256(nul_wire).hexdigest(),
    }
    print(f"SQLite, Lean and CPython agree on ordered CSV rows and exact {len(emitted)}-byte wire; "
          f"one-under cap and NUL controls passed. {hashes}")
    assert hashes == PINS, hashes


if __name__ == "__main__":
    main()
