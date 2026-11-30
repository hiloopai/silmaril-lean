"""Reproduce and independently read the pinned Arrow dictionary streams."""

from pathlib import Path

import pyarrow as pa
import pyarrow.ipc as ipc


HERE = Path(__file__).resolve().parents[2] / "tests/formats/arrow-ipc/dictionary"


def stream(schema, batches, *, deltas=False):
    output = pa.BufferOutputStream()
    options = ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5,
        use_legacy_format=False,
        emit_dictionary_deltas=deltas,
    )
    with ipc.new_stream(output, schema, options=options) as writer:
        for indices, dictionary in batches:
            array = pa.DictionaryArray.from_arrays(
                pa.array(indices, type=schema[0].type.index_type),
                pa.array(dictionary, type=pa.string()),
                ordered=schema[0].type.ordered,
            )
            writer.write_batch(pa.record_batch([array], schema=schema))
    return output.getvalue().to_pybytes()


def fixtures():
    values = ["é", "", None, "😀"]
    schema = pa.schema([pa.field("label", pa.dictionary(pa.int32(), pa.string(), ordered=True))])
    narrow = pa.schema([pa.field("label", pa.dictionary(pa.int16(), pa.string()))])
    base = ["été", ""]
    first_delta = base + [None, "🧪"]
    second_delta = first_delta + ["雪"]
    return {
        "base.arrows": (
            stream(schema, [([2, 0, None, 3, 1, 0], values), ([], values), ([3, None, 0], values)]),
            [["label"], [[None, "é", None, "😀", "", "é"], [], ["😀", None, "é"]]],
        ),
        "empty-dictionary.arrows": (
            stream(schema, [([None, None], []), ([], [])]),
            [["label"], [[None, None], []]],
        ),
        "schema-only.arrows": (stream(schema, []), [["label"], []]),
        "delta.arrows": (
            stream(schema, [([0], ["x"]), ([1], ["x", "y"])], deltas=True),
            [["label"], [["x"], ["y"]]],
        ),
        "midstream-deltas.arrows": (
            stream(schema, [
                ([1, None, 0], base),
                ([3, 0, 2, None], first_delta),
                ([], first_delta),
                ([4, 2, 1, 3, 0], second_delta),
                ([2, 4, None], second_delta),
            ], deltas=True),
            [["label"], [
                ["", None, "été"], ["🧪", "été", None, None], [],
                ["雪", None, "", "🧪", "été"], [None, "雪", None],
            ]],
        ),
        "replacement.arrows": (
            stream(schema, [([0], ["x"]), ([0], ["y"])]),
            [["label"], [["x"], ["y"]]],
        ),
        "int16.arrows": (stream(narrow, [([0], ["x"])]), [["label"], [["x"]]]),
    }


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="write producer bytes")
    args = parser.parse_args()
    assert pa.__version__ == "26.0.1"
    for name, (produced, expected) in fixtures().items():
        path = HERE / name
        if args.regenerate:
            path.write_bytes(produced)
        pinned = path.read_bytes()
        assert pinned == produced, f"PyArrow reproduction differs for {name}"
        reader = ipc.open_stream(pinned)
        actual = [reader.schema.names, [batch.column(0).to_pylist() for batch in reader]]
        assert actual == expected, (name, actual, expected)
        print(f"{name}: reproduced and read by PyArrow {pa.__version__}")


if __name__ == "__main__":
    main()
