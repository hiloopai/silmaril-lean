"""Check annotated Parquet observations using pinned SQLite and PyArrow producers."""

from hashlib import sha256
import json
from pathlib import Path
import platform
from runpy import run_path
import sqlite3
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
RUNNER = HERE.parents[2] / ".lake/build/bin/sqlite-result-text-parquet-regression"
VERSIONS = ("CPython", "3.13.5", "3.46.1", "26.0.1", "26.0.1")
PINS = {
    "int-first": "f29d172e96a07b903dc2cd532ece3de8c062db6ab705eb30c4ed0d92339d313b",
    "text-first": "b8ee24278df6d58cf59091edf35da55d7feb59ab74d7fc6edb5151919cba5b14",
    "missing-annotation": "aa00342334865f6069daafe490e8e080b0d7ce73b522a1a46c306a3b23cca15e",
    "json-annotation": "0c0ff1fb215a88f1ce2bc0ae2ee1c99e96ddcd657498ed4edfa518cdee5cbd0f",
    "malformed-utf8": "7aa30655aa63e52c0e85b6c7bf77e231e3cb1fc4609a605db049916ad4be7bce",
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def tables():
    # Reuse the landed SQLite oracle, including the full UTF-8 byte comparison around NUL.
    names, rows = run_path(str(HERE.parent / "sqlite-result-text/oracle.py"))["sqlite_result"]()
    integers, strings = zip(*rows)
    table = pa.Table.from_arrays([pa.array(integers, pa.int32()), pa.array(strings, pa.string())], names=names)
    missing = table.set_column(1, names[1], pa.array([None if s is None else s.encode("utf-8") for s in strings]))
    wrong = table.set_column(1, names[1], pa.array([None if s is None else json.dumps(s) for s in strings], pa.json_()))
    return table, table.select([1, 0]), missing.select([1, 0]), wrong.select([1, 0])


def produce(path, table, page_version, group_size):
    pq.write_table(table, path, version="2.6", data_page_version=page_version, row_group_size=group_size,
                   compression="NONE", use_dictionary=False, write_statistics=False, store_schema=False)


def produce_fixtures(folder):
    int_first, text_first, missing, wrong = tables()
    produce(folder / "int-first.parquet", int_first, "1.0", 3)
    produce(folder / "text-first.parquet", text_first, "2.0", 2)
    produce(folder / "missing-annotation.parquet", missing, "1.0", 2)
    produce(folder / "json-annotation.parquet", wrong, "1.0", 2)
    raw = (folder / "text-first.parquet").read_bytes()
    nul_value = bytes.fromhex("e99baa00f09f9982")
    require(raw.count(nul_value) == 1, "Expected one complete NUL payload in the data area")
    # Replace a single UTF-8 continuation byte inside group 1, keeping length and framing.
    (folder / "malformed-utf8.parquet").write_bytes(raw.replace(nul_value, bytes.fromhex("e9ffaa00f09f9982")))
    return int_first, text_first


def observation(path, expected, group_sizes):
    with pq.ParquetFile(path) as file:
        require(file.schema_arrow.equals(expected.schema), f"{path.name}: ordered Arrow schema differs")
        require([file.metadata.row_group(i).num_rows for i in range(file.num_row_groups)] == group_sizes,
                f"{path.name}: footer group sizes differ")
        require(file.read().equals(expected), f"{path.name}: exact ordered rows differ")
        for position, field in enumerate(expected.schema):
            leaf = file.schema.column(position)
            require(leaf.name == field.name, f"{path.name}: leaf order differs")
            if pa.types.is_string(field.type):
                require(leaf.physical_type == "BYTE_ARRAY" and str(leaf.logical_type) == "String"
                        and leaf.converted_type == "UTF8", f"{path.name}: STRING/UTF8 annotations differ")
            else:
                require(leaf.physical_type == "INT32", f"{path.name}: integer physical type differs")
            for index in range(file.num_row_groups):
                chunk = file.metadata.row_group(index).column(position)
                require(chunk.path_in_schema == field.name and chunk.compression == "UNCOMPRESSED"
                        and set(chunk.encodings) <= {"PLAIN", "RLE"}, f"{path.name}: unexpected chunk profile")


def check_pin(path):
    digest = sha256(path.read_bytes()).hexdigest()
    require(digest == PINS[path.stem], f"{path.name}: producer digest differs ({digest})")
    print(f"{digest}  {path.name}")


def main():
    actual = (platform.python_implementation(), platform.python_version(), sqlite3.sqlite_version,
              pa.__version__, pa.cpp_build_info.version)
    require(actual == VERSIONS, f"Use the pinned oracle {VERSIONS}, found {actual}")
    with tempfile.TemporaryDirectory() as scratch:
        folder = Path(scratch)
        int_first, text_first = produce_fixtures(folder)
        for name, expected, sizes in (("int-first", int_first, [3, 3, 1]), ("text-first", text_first, [2, 2, 2, 1])):
            incoming = folder / f"{name}.parquet"
            outgoing = folder / f"{name}.lean.parquet"
            check_pin(incoming)
            observation(incoming, expected, sizes)
            subprocess.run([RUNNER, name, incoming, outgoing], check=True)
            observation(outgoing, expected, [expected.num_rows])
        for name in ("missing-annotation", "json-annotation", "malformed-utf8"):
            incoming = folder / f"{name}.parquet"
            check_pin(incoming)
            subprocess.run([RUNNER, name, incoming], check=True)
    print("SQLite/PyArrow verified annotated Parquet in both orders and all three refusal fixtures")


if __name__ == "__main__":
    main()
