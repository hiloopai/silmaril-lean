"""Compare Lean's bounded Arrow IPC row filter to pinned PyArrow compute."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess

import pyarrow as pa
import pyarrow.compute as pc


HERE = Path(__file__).resolve().parent
EOS = bytes.fromhex("ffffffff00000000")


def write_stream(path, schema, batches):
    with pa.ipc.new_stream(path, schema) as stream:
        for batch in batches:
            stream.write_batch(batch)


def batch(schema, keys, texts, ids):
    return pa.RecordBatch.from_arrays(
        [pa.array(keys, pa.int32()), pa.array(texts, pa.string()), pa.array(ids, pa.int32())],
        schema=schema,
    )


def check_output(out, name, schema, expected):
    wire = (out / f"{name}.lean.arrows").read_bytes()
    with pa.ipc.open_stream(wire) as reader:
        assert reader.schema.equals(schema, check_metadata=True), name
        actual = list(reader)
        assert reader.stats.num_messages == 1 + len(expected), name
    assert wire.endswith(EOS), name
    assert [item.num_rows for item in actual] == [item.num_rows for item in expected], name
    for observed, wanted in zip(actual, expected, strict=True):
        assert observed.equals(wanted, check_metadata=True), name
    print(f"{sha256(wire).hexdigest()}  {name}.lean.arrows", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"

    schema = pa.schema([
        pa.field("clé", pa.int32()),
        pa.field("clé", pa.string()),
        pa.field("id", pa.int32(), nullable=False),
    ])
    mixed = [
        batch(schema, [-2**31, None, 2**31 - 1, -2**31, 0, None, -1, 1, -3, 7],
              [None, "", "雪", None, "", None, "é", "e\u0301", "long 🌿", ""],
              [1, 2, 3, 1, 4, 5, 6, 7, 8, 9]),
        batch(schema, [], [], []),
        batch(schema, [0, None], [None, ""], [10, 11]),
        batch(schema, [-4, 2], ["", None], [12, 13]),
    ]
    write_stream(out / "mixed.arrows", schema, mixed)
    write_stream(out / "schema-only.arrows", schema, [])
    zero = pa.RecordBatch.from_struct_array(pa.array([{}, {}], type=pa.struct([])))
    write_stream(out / "zero-width.arrows", zero.schema, [zero])
    write_stream(out / "int64.arrows", pa.schema([pa.field("wide", pa.int64())]), [])

    subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", str(HERE / "Check.lean"), str(out)],
        cwd=HERE.parents[1], check=True,
    )

    def filtered(mask):
        return [item.filter(mask(item), null_selection_behavior="drop") for item in mixed]

    signed = filtered(lambda item: pc.less(item.column(0), pa.scalar(0, pa.int32())))
    assert [item.num_rows for item in signed] == [4, 0, 0, 1]
    assert signed[0].column(2).to_pylist() == [1, 1, 6, 8]
    check_output(out, "signed", schema, signed)
    check_output(out, "text", schema, filtered(lambda item: pc.equal(item.column(1), "")))
    check_output(out, "null", schema, filtered(lambda item: pc.is_null(item.column(0))))
    check_output(out, "unknown", schema, filtered(lambda item: pa.nulls(item.num_rows, pa.bool_())))
    check_output(out, "schema-only", schema, [])
    check_output(out, "zero-width", zero.schema, [zero])
    print("PyArrow agrees on ordered nullable rows, schema, batch ordinals and EOS.")


if __name__ == "__main__":
    main()
