"""Check the bounded mixed CSV named bridge through genuine Arrow IPC."""

import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DIALECT = {"delimiter": "\t", "quotechar": "'", "lineterminator": "\n", "doublequote": True}
DIALECT_PINS = {
    "producer/dialect.arrows": "39fa61d4912c7350f00cb63607832052533c56c90e6fb1bb0bfb553c40fbb6a6",
    "dialect.python.csv": "4b8afb6fbe5c64ee0d6a9c9f0ef7a20adb62cadffd4f218b7d47b51d38e5d06f",
    "dialect.csv": "4b8afb6fbe5c64ee0d6a9c9f0ef7a20adb62cadffd4f218b7d47b51d38e5d06f",
    "dialect.arrows": "6c33d895fb7206f47d28c458fd6aea7c9ecadb40ce2e7a08a7a02b78bf055174",
}


def write_dialect_case(out, forward):
    name = "nom'\t雪"
    schema = pa.schema([
        pa.field(name, pa.string_view()),
        pa.field("amount", pa.int32()),
        pa.field(name, pa.string()),
        pa.field("required", pa.int32(), nullable=False),
    ])
    columns = [
        ["", None, "O'Brien\t東京\r\n🙂", 'unselected "quote"'],
        [-2147483648, 7, None, 2147483647],
        ["N", "T", 'say "hey"\\', None],
        [1, 2, 3, 4],
    ]
    source = out / "producer" / "dialect.arrows"
    forward["write_stream"](source, schema, [forward["make_batch"](schema, columns)])
    rows = forward["expected_csv"](source)
    with (out / "dialect.python.csv").open("w", encoding="utf-8", newline="") as stream:
        csv.writer(stream, **DIALECT, quoting=csv.QUOTE_ALL).writerows(rows)
    return schema


def check_pin(path, expected):
    digest = sha256(path.read_bytes()).hexdigest()
    assert digest == expected, f"{path.name}: fixture hash changed"
    print(f"{digest}  {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    out = parser.parse_args().out.resolve()
    producer = out / "producer"
    producer.mkdir(parents=True, exist_ok=True)
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    forward = run_path(str(ROOT / "scripts/arrow-mixed-scan-csv-oracle/check.py"))
    reverse = run_path(str(ROOT / "scripts/typed-csv-to-mixed-ipc-oracle/check.py"))
    forward["write_ipc"](producer)
    dialect_schema = write_dialect_case(out, forward)
    subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", str(HERE / "Check.lean"), str(out)],
        cwd=ROOT, check=True,
    )
    for name, prior in [("mixed", "mixed"), ("schema-only", "header-only"), ("zero-width", "zero-width")]:
        original = producer / f"{name}.arrows"
        check_pin(original, forward["PINS"][f"{name}.arrows"])
        with pa.ipc.open_stream(original.read_bytes()) as stream:
            schema = stream.schema
        with (out / f"{name}.csv").open(encoding="utf-8", newline="") as stream:
            assert list(csv.reader(stream, strict=True)) == forward["expected_csv"](original)
        reverse["compare"](out, name, schema)
        check_pin(out / f"{name}.csv", forward["PINS"][f"{name}.lean.csv"])
        check_pin(out / f"{name}.arrows", reverse["PINS"][f"{prior}.arrows"])
    assert (out / "dialect.csv").read_bytes() == (out / "dialect.python.csv").read_bytes()
    reverse["compare"](out, "dialect", dialect_schema, **DIALECT)
    for name, digest in DIALECT_PINS.items():
        check_pin(out / name, digest)
    print("CPython and PyArrow verified four streams, including named apostrophe TSV with LF.")


if __name__ == "__main__":
    main()
