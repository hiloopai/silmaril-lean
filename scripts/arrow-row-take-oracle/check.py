"""Compare Lean's positional take with PyArrow on the pinned mixed IPC stream."""

import argparse
from hashlib import sha256
from pathlib import Path

import pyarrow as pa


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "tests/formats/arrow-ipc/nullable-int32-utf8.arrows"
SOURCE_SHA256 = "9870303ab59b2f7ffaaccbc4cdd2227942fb6fd3b2acdc8771e641578cb862ae"
OUTPUT_SHA256 = {
    "reordered": "996a71bca7663cc85e419a8ba3a958f92ca6c21568d4084226274cb81f7fdbca",
    "empty": "496a4aabf20c16441a40df3b74173b4b74069d99fcb5dd29d44b5441c6597f98",
}
EOS = bytes.fromhex("ffffffff00000000")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Output directory of arrow_ipc_metadata_tests")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"

    original = SOURCE.read_bytes()
    assert sha256(original).hexdigest() == SOURCE_SHA256
    with pa.ipc.open_stream(original) as reader:
        schema = reader.schema
        batches = list(reader)
    assert [batch.num_rows for batch in batches] == [4, 0, 1, 1]
    table = pa.Table.from_batches(batches, schema=schema)

    for name, ordinals in (("reordered", [5, 2, 4, 0, 2, 0]), ("empty", [])):
        wire = (args.output / f"row-take-{name}.arrows").read_bytes()
        expected = table.take(pa.array(ordinals, type=pa.int64()))
        assert wire.endswith(EOS), name
        with pa.ipc.open_stream(wire) as reader:
            assert reader.schema.equals(schema, check_metadata=True), name
            selected, = list(reader)
            assert reader.stats.num_messages == 2, name
        assert selected.num_rows == len(ordinals), name
        actual = pa.Table.from_batches([selected], schema=schema)
        assert actual.equals(expected, check_metadata=True), name
        digest = sha256(wire).hexdigest()
        assert digest == OUTPUT_SHA256[name], name
        print(f"{digest}  row-take-{name}.arrows")
    print("PyArrow 26.0.1 agrees on positional take, schema and nulls through EOS")


if __name__ == "__main__":
    main()
