"""Verify Arrow IPC file fixture hashes or reproduce them with pinned PyArrow."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
STREAM = json.loads((HERE / "fixture.json").read_text(encoding="utf-8"))
MANIFEST = json.loads((HERE / "file-fixtures.json").read_text(encoding="utf-8"))


def generate():
    import numpy as np
    import pyarrow as pa

    producer = STREAM["producer"]
    assert np.__version__ == producer["numpy_version"]
    assert pa.__version__ == pa.cpp_build_info.version == producer["version"]
    schema = pa.schema([pa.field("n", pa.int32()), pa.field("téxt", pa.string())])
    options = pa.ipc.IpcWriteOptions(
        metadata_version=pa.ipc.MetadataVersion.V5, use_legacy_format=False, compression=None
    )
    flat = [
        pa.RecordBatch.from_arrays(
            [pa.array([row[field.name] for row in rows], type=field.type) for field in schema],
            schema=schema,
        )
        for rows in STREAM["batches"]
    ]
    zero_columns = [
        pa.RecordBatch.from_struct_array(pa.array([{}] * count, type=pa.struct([])))
        for count in [3, 0]
    ]
    dictionary = pa.record_batch([pa.array(["é", None, "é"]).dictionary_encode()], names=["d"])
    wide = pa.record_batch([pa.array([1], type=pa.int64())], names=["wide"])
    specimens = {
        "file-mixed.arrow": (schema, flat, STREAM["batches"]),
        "file-schema-only.arrow": (schema, [], []),
        "file-zero-columns.arrow": (pa.schema([]), zero_columns, [[{}, {}, {}], []]),
        "file-dictionary.arrow": (dictionary.schema, [dictionary], [[{"d": "é"}, {"d": None}, {"d": "é"}]]),
        "file-int64.arrow": (wide.schema, [wide], [[{"wide": 1}]]),
    }
    dictionary_schema = pa.schema([pa.field("label", pa.dictionary(pa.int32(), pa.string(), ordered=True))])
    specimens["dictionary/file-schema-only.arrow"] = (dictionary_schema, [], [])
    values = ["é", "", None, "😀"]
    base = ["é", ""]
    first_delta = base + ["雪", None]
    final = first_delta + ["😀"]
    dictionary_cases = {
        "dictionary/file-base.arrow": (
            [([2, 0, None, 3, 1, 0], values), ([], values), ([3, None, 0], values)],
            [[None, "é", None, "😀", "", "é"], [], ["😀", None, "é"]],
        ),
        "dictionary/file-empty.arrow": ([([None, None], []), ([], [])], [[None, None], []]),
        "dictionary/file-delta.arrow": ([([0], ["x"]), ([1], ["x", "雪"])], [["x"], ["雪"]]),
        "dictionary/file-multi-delta.arrow": (
            [([0, None, 1], base), ([], base), ([2, 3, 0], first_delta), ([4, 2, 1], final)],
            [["é", None, ""], [], ["雪", None, "é"], ["😀", "雪", ""]],
        ),
    }
    for name, (inputs, expected) in dictionary_cases.items():
        flat = [pa.record_batch([pa.DictionaryArray.from_arrays(
            pa.array(indices, type=pa.int32()), pa.array(dictionary, type=pa.string()), ordered=True,
        )], schema=dictionary_schema) for indices, dictionary in inputs]
        specimens[name] = (dictionary_schema, flat, [[{"label": value} for value in rows] for rows in expected])
    for name, (fields, batches, expected) in specimens.items():
        options.emit_dictionary_deltas = name in {"dictionary/file-delta.arrow", "dictionary/file-multi-delta.arrow"}
        sink = pa.BufferOutputStream()
        with pa.ipc.new_file(sink, fields, options=options) as output:
            for batch in batches:
                output.write_batch(batch)
        data = sink.getvalue().to_pybytes()
        with pa.ipc.open_file(data) as reader:
            assert reader.schema == fields
            observed = [reader.get_batch(i) for i in range(reader.num_record_batches)]
            assert [batch.num_rows for batch in observed] == [len(rows) for rows in expected]
            assert [batch.to_pylist() for batch in observed] == expected
            if name in dictionary_cases:
                assert [batch.column(0).indices.to_pylist() for batch in observed] == [
                    indices for indices, _ in dictionary_cases[name][0]
                ]
            if name == "dictionary/file-schema-only.arrow":
                table = reader.read_all()
                assert table.schema == dictionary_schema and table.num_rows == 0
                assert table.column(0).num_chunks == 0
                footer_start = len(data) - 10 - int.from_bytes(data[-10:-6], "little", signed=True)
                assert data[footer_start - 8:footer_start] == b"\xff" * 4 + b"\0" * 4
                messages = list(pa.ipc.MessageReader.open_stream(data[8:footer_start]))
                assert len(messages) == 1 and messages[0].type == "schema"
                body = messages[0].body
                assert body is None or body.size == 0
            if name == "dictionary/file-multi-delta.arrow":
                assert all(batch.column(0).dictionary.to_pylist() == final for batch in observed)
                footer_start = len(data) - 10 - int.from_bytes(data[-10:-6], "little", signed=True)
                messages = pa.ipc.MessageReader.open_stream(data[8:footer_start])
                assert [message.type for message in messages] == [
                    "schema", "dictionary", "record batch", "record batch", "dictionary",
                    "record batch", "dictionary", "record batch",
                ]
        yield name, data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    fixtures = MANIFEST["sha256"]
    sources = generate() if args.regenerate else ((name, (HERE / name).read_bytes()) for name in fixtures)
    for name, data in sources:
        digest = hashlib.sha256(data).hexdigest()
        if digest != fixtures[name]:
            raise SystemExit(f"{name}: unexpected SHA-256 {digest}")
        if args.regenerate:
            (HERE / name).write_bytes(data)
        print(f"{name}: SHA-256 {digest}")


if __name__ == "__main__":
    main()
