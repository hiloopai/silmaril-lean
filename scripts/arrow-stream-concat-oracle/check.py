"""Regenerate both PyArrow sources and compare the Lean stream to ordered append."""

import argparse
from hashlib import sha256
from pathlib import Path
import runpy

import pyarrow as pa


ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests/formats/arrow-ipc"
RIGHT_PATH = FIXTURES / "stream-concat-right.arrows"
RIGHT_ROWS = [
    [{"n": -9, "téxt": "🙂"}, {"n": None, "téxt": "右"}],
    [],
    [{"n": 42, "téxt": None}],
]
RIGHT_SHA256 = "a57261d3ed5b56acb3086f18cfe1d58e2e7443e1d387bc87b39bcccd13f5bd72"
OUTPUT_SHA256 = "2d97f5853c16ff3e1d490bdd3bc23bce39f31a18b3ac5ca9e84099db32920c0d"
EOS = bytes.fromhex("ffffffff00000000")


def generate_right(schema):
    sink = pa.BufferOutputStream()
    options = pa.ipc.IpcWriteOptions(
        metadata_version=pa.ipc.MetadataVersion.V5, use_legacy_format=False, compression=None
    )
    with pa.ipc.new_stream(sink, schema, options=options) as writer:
        for rows in RIGHT_ROWS:
            writer.write_batch(pa.RecordBatch.from_pylist(rows, schema=schema))
    return sink.getvalue().to_pybytes()


def read_stream(wire):
    assert wire.endswith(EOS)
    with pa.BufferReader(wire) as carrier, pa.ipc.open_stream(carrier) as reader:
        schema = reader.schema
        batches = list(reader)
        assert carrier.tell() == len(wire)
        assert reader.stats.num_messages == len(batches) + 1
    return schema, batches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Output directory of arrow_ipc_metadata_tests")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"

    source = runpy.run_path(str(FIXTURES / "fixture.py"))
    manifest = source["MANIFEST"]
    left = source["generate"]()
    assert sha256(left).hexdigest() == manifest["sha256"]
    assert left == (FIXTURES / manifest["path"]).read_bytes()
    schema, left_batches = read_stream(left)

    right = generate_right(schema)
    assert sha256(right).hexdigest() == RIGHT_SHA256
    assert right == RIGHT_PATH.read_bytes()
    right_schema, right_batches = read_stream(right)
    assert right_schema.equals(schema, check_metadata=True)
    assert [batch.to_pylist() for batch in right_batches] == RIGHT_ROWS

    output = (args.output / "stream-concat.arrows").read_bytes()
    result_schema, result_batches = read_stream(output)
    assert result_schema.equals(schema, check_metadata=True)
    assert [batch.num_rows for batch in result_batches] == [4, 0, 1, 1, 2, 0, 1]
    assert all(actual.equals(expected) for actual, expected in
               zip(result_batches, left_batches + right_batches, strict=True))
    tables = [pa.Table.from_batches(batches, schema=schema) for batches in (left_batches, right_batches)]
    expected = pa.concat_tables(tables)
    assert pa.Table.from_batches(result_batches, schema=schema).equals(expected, check_metadata=True)
    digest = sha256(output).hexdigest()
    assert digest == OUTPUT_SHA256
    print(f"{RIGHT_SHA256}  {RIGHT_PATH.name} (regenerated)")
    print(f"{digest}  stream-concat.arrows ({len(output)} bytes)")
    print("PyArrow 26.0.1 regenerated both inputs and verified the Lean schema, batches, rows and EOS")


if __name__ == "__main__":
    main()
