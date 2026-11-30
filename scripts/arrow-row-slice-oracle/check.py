"""Check Lean's flat Arrow IPC row slices against pinned PyArrow."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess

import pyarrow as pa


HERE = Path(__file__).resolve().parent
EOS = bytes.fromhex("ffffffff00000000")


def write_stream(path, schema, batches):
    with pa.ipc.new_stream(path, schema) as stream:
        for batch in batches:
            stream.write_batch(batch)


def batch(schema, numbers, words, ids):
    return pa.RecordBatch.from_arrays(
        [pa.array(numbers, pa.int32()), pa.array(words, pa.string()), pa.array(ids, pa.int32())],
        schema=schema,
    )


def check_output(out, name, source, offset, length, counts):
    wire = (out / f"{name}.lean.arrows").read_bytes()
    with pa.ipc.open_stream(wire) as reader:
        assert reader.schema.equals(source.schema, check_metadata=True), name
        batches = list(reader)
        assert reader.stats.num_messages == 1 + len(counts), name
    assert wire.endswith(EOS), name
    assert [item.num_rows for item in batches] == counts, name
    actual = pa.Table.from_batches(batches, schema=source.schema)
    expected = source.slice(offset, length)
    assert actual.num_rows == expected.num_rows, name
    assert actual.equals(expected, check_metadata=True), name
    print(f"{sha256(wire).hexdigest()}  {name}.lean.arrows", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    out = parser.parse_args().out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"

    schema = pa.schema([
        pa.field("clé", pa.int32()),
        pa.field("clé", pa.string()),
        pa.field("id", pa.int32(), nullable=False),
    ])
    mixed = [
        batch(schema, [7, -2**31], ["before", None], [0, 1]),
        batch(schema, [], [], []),
        batch(schema, [-2**31, None, 2], [None, "雪🌿", ""], [1, 2, 3]),
        batch(schema, [3, 2**31 - 1], [None, "late-witness"], [4, 5]),
    ]
    write_stream(out / "mixed.arrows", schema, mixed)
    write_stream(out / "schema-only.arrows", schema, [])

    zero_width = [
        pa.RecordBatch.from_struct_array(pa.array([{}] * count, type=pa.struct([])))
        for count in (3, 0, 2)
    ]
    empty_schema = zero_width[0].schema
    write_stream(out / "zero-width.arrows", empty_schema, zero_width)

    raw = (out / "mixed.arrows").read_bytes()
    assert raw.count(b"late-witness") == 1
    (out / "late-invalid-utf8.arrows").write_bytes(raw.replace(b"late-witness", b"\xffate-witness"))

    subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", str(HERE / "Check.lean"), str(out)],
        cwd=HERE.parents[1], check=True,
    )

    table = pa.Table.from_batches(mixed, schema=schema)
    for name, offset, length, counts in [
        ("spanning", 1, 5, [1, 0, 3, 1]),
        ("boundary", 2, 2, [0, 0, 2, 0]),
        ("clipped", 4, 100, [0, 0, 1, 2]),
        ("zero-length", 2, 0, [0, 0, 0, 0]),
        ("past-end", 8, 1, [0, 0, 0, 0]),
    ]:
        check_output(out, name, table, offset, length, counts)
    check_output(out, "schema-only", pa.Table.from_batches([], schema=schema), 1, 5, [])
    check_output(out, "zero-width", pa.Table.from_batches(zero_width, schema=empty_schema), 2, 2,
                 [1, 0, 1])
    print("PyArrow agrees on sliced rows, schema, exact batch counts and EOS.")


if __name__ == "__main__":
    main()
