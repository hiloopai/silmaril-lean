"""Check Lean-written Arrow IPC bodies, streams or files with the pinned PyArrow reader."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

import numpy as np
import pyarrow as pa

HERE = Path(__file__).resolve().parent
PRODUCER = json.loads((HERE / "fixture.json").read_text(encoding="utf-8"))["producer"]
TYPES = {"int32": (pa.int32(), 2), "utf8": (pa.string(), 3)}
CASES = {
    "mixed": (
        [("n", True, "int32"), ("téxt", True, "utf8")],
        [(-2147483648, "é"), (None, ""), (2147483647, None), (-1, "雪"),
         (0, "🧪"), (None, None), (42, "a"), (17, ""), (8, "λ")],
    ),
    "empty": ([("n", False, "int32"), ("téxt", True, "utf8")], []),
    "zero-columns": ([], [(), (), ()]),
}
DICTIONARY_FILES = {
    "dictionary-mixed": (
        "724b371dec519705a7412a3f985cc8f6148595742f6a60a8390282fa85c1c63e",
        ("état", True, True), ["é", None, "", "雪", "🧪"],
        [([4, 1, None, 2, 0], ["🧪", None, None, "", "é"]), ([], []), ([3, 0, 1], ["雪", "é", None])],
    ),
    "dictionary-required": (
        "2d64346f6a10fc91dfd12588d0d767409c069f757bbd4be0a541bb6adae0e75c",
        ("", False, False), ["x", "x"], [([1, 0], ["x", "x"])],
    ),
    "dictionary-empty": (
        "54b2af3d1fbbccacc8de783b0aebc0561c3867826428d2cb561654775c0d0f6b",
        ("label", True, False), [], [([None, None], [None, None]), ([], [])],
    ),
    "dictionary-no-records": (
        "64c0efff2c3519225f7b3b9a72f932fbbe01f905c42a872121870b0535b931be",
        ("label", True, False), ["unused"], [],
    ),
}
DICTIONARY_DELTA_FILES = {
    "dictionary-delta-mixed": (
        "5af5f46e6ba59c4920cce7c44d6396d3e0657ec3dccc5bec39a435c67210cbcc",
        ("état", True, True), ["é", None, "", "雪", None, "🧪"],
        [([5, 4, None, 2, 0], ["🧪", None, None, "", "é"]), ([], []), ([3, 1, 5], ["雪", None, "🧪"])],
    ),
    "dictionary-delta-empty-base": (
        "997039a2bb481b282c5c0dbc9a213bc869376153a105bb11b1e25f690bd6cebb",
        ("label", True, False), [None, "雪"], [([0, None, 1], [None, None, "雪"]), ([], [])],
    ),
    "dictionary-delta-empty": (
        "0a89a656c0e7c13d20855579056456e28dfbc85c901b1a80e4ee4fc7549b15d2",
        ("label", True, False), [], [([None], [None]), ([], [])],
    ),
}
DICTIONARY_STREAMS = {
    "dictionary-stream-interleaved": (
        "b1164ba8692f3e9d6730ffaf9023a528ee48fa79672485498c9effd9f99cd338",
        ("état", True, True),
        ["schema", "dictionary", "record batch", "dictionary", "record batch", "dictionary",
         "record batch", "record batch"],
        [(["é", None], [0, 1, None], ["é", None, None]),
         (["é", None, "", "雪"], [3, 2, 1], ["雪", "", None]),
         (["é", None, "", "雪", None, "🧪"], [], []),
         (["é", None, "", "雪", None, "🧪"], [5, 4, 0], ["🧪", None, "é"])],
    ),
    "dictionary-stream-empty-base": (
        "1bcacf737b2a7f0aa1f7a5b5b2768606af757c7644f623738ae12e4fb6330499",
        ("label", True, False),
        ["schema", "dictionary", "record batch", "dictionary", "record batch", "dictionary", "record batch"],
        [([], [None], [None]), ([], [], []), ([None, "雪"], [1, 0], ["雪", None])],
    ),
}
DICTIONARY_REPLACEMENT_STREAM = (
    "7c847d3afa6a6f312a4bb39a576e78fd7423f3c1785f9cb83602a0c4132ae86e",
    ("état", True, True),
    ["schema", "dictionary", "record batch", "dictionary", "record batch", "dictionary",
     "record batch", "dictionary", "record batch"],
    [(["old", "gone", "retired"], [0, 2, None], ["old", "retired", None]),
     (["néw"], [0, None], ["néw", None]),
     (["néw", None, "雪"], [2, 1, 0], ["雪", None, "néw"]),
     ([], [None], [None])],
)
TWO_DICTIONARY_FIELDS = [("étiquette", True, True), ("place", True, False)]
TWO_DICTIONARY_BASES = [["é", None, "", "🧪"], ["雪", "東京"]]
TWO_DICTIONARY_BATCHES = [
    [([3, None, 1, 2], ["🧪", None, None, ""]), ([1, 0, None, 1], ["東京", "雪", None, "東京"])],
    [([], []), ([], [])],
    [([0, 3], ["é", "🧪"]), ([None, 0], [None, "雪"])],
]
TWO_DICTIONARY_STREAMS = {
    "dictionary-stream-two-first": (
        "486c153f3d5ff56385a96890f402d3a30f8a20e613816f6d3b123dd7661f8f71",
        [-13, 42], [-13, 42], TWO_DICTIONARY_FIELDS, TWO_DICTIONARY_BASES, TWO_DICTIONARY_BATCHES,
    ),
    "dictionary-stream-two-second": (
        "58dc1d5d10eba1326c1cf9b3afd2e139635c7da1b0a42dd2996a3e39542d7278",
        [-13, 42], [42, -13], TWO_DICTIONARY_FIELDS, TWO_DICTIONARY_BASES, TWO_DICTIONARY_BATCHES,
    ),
    "dictionary-stream-two-empty-base": (
        "ff59cec03d14632fe2ab9c691d252cba7ba92f273fc258589b16bf7fbed7bdc9",
        [0, 1], [1, 0], [("", True, False), ("required", False, False)], [[], ["x"]],
        [[([None, None], [None, None]), ([0, 0], ["x", "x"])], [([], []), ([], [])]],
    ),
}
MANY_DICTIONARY_IDS = [-13, 42, 0, -7]
MANY_DICTIONARY_FIELDS = [
    ("étiquette", True, True), ("place", True, False), ("required", False, False), ("empty", True, False),
]
MANY_DICTIONARY_BASES = [["é", None, "", "🍐"], ["雪", "Paris"], ["fixed"], []]
MANY_DICTIONARY_BATCHES = [
    [([3, None, 1, 0], ["🍐", None, None, "é"]), ([1, 0, None, 0], ["Paris", "雪", None, "雪"]),
     ([0] * 4, ["fixed"] * 4), ([None] * 4, [None] * 4)],
    [([], []), ([], []), ([], []), ([], [])],
    [([0, 2], ["é", ""]), ([None, 1], [None, "Paris"]), ([0, 0], ["fixed", "fixed"]), ([None, None], [None, None])],
]
MANY_DICTIONARY_STREAMS = {
    "dictionary-stream-many-schema": (
        "275b4791341f4ae89b21aac44e45a1d1ddf8f54939865ed0674a8770529e6ffb", MANY_DICTIONARY_IDS,
    ),
    "dictionary-stream-many-permuted": (
        "94d50dd41a5f41f65d59fe49516644bede87932ce3d672e0f35ab9b52196ca4e", [0, -13, -7, 42],
    ),
}


def check(directory, name, schema, expected):
    meta = json.loads((directory / f"{name}.json").read_text(encoding="utf-8"))
    body = (directory / f"{name}.body").read_bytes()
    row_count = meta["rowCount"]
    assert row_count == len(expected)
    assert len(body) % 8 == 0
    assert [(f["name"], f["nullable"], f["type"]) for f in meta["fields"]] == schema
    assert len(meta["nodes"]) == len(schema)
    assert len(meta["buffers"]) == sum(TYPES[kind][1] for _, _, kind in schema)
    ranges = iter(meta["buffers"])
    arrays = []
    fields = []
    previous_end = 0
    for (field, nullable, kind), node in zip(schema, meta["nodes"], strict=True):
        arrow_type, buffer_count = TYPES[kind]
        fields.append(pa.field(field, arrow_type, nullable=nullable))
        assert node["length"] == row_count
        buffers = []
        for index in range(buffer_count):
            descriptor = next(ranges)
            start, size = descriptor["offset"], descriptor["length"]
            assert size >= 0
            assert start % 8 == 0 and previous_end <= start <= len(body) - size
            assert not any(body[previous_end:start])
            buffers.append(None if index == 0 and size == 0
                           else pa.py_buffer(memoryview(body)[start:start + size]))
            previous_end = start + size
        array = pa.Array.from_buffers(arrow_type, row_count, buffers, null_count=-1)
        assert array.null_count == node["nullCount"]
        assert nullable or array.null_count == 0
        array.validate(full=True)
        arrays.append(array)
    assert not any(body[previous_end:])
    if arrays:
        batch = pa.RecordBatch.from_arrays(arrays, schema=pa.schema(fields))
    else:
        assert not body
        batch = pa.RecordBatch.from_struct_array(pa.array([{}] * row_count, type=pa.struct([])))
    assert batch.num_rows == row_count
    batch.validate(full=True)
    assert [tuple(row.values()) for row in batch.to_pylist()] == expected
    print(f"{name}: {row_count} rows, {len(body)} body bytes, SHA-256 {hashlib.sha256(body).hexdigest()}")


def check_batches(schema, batches, fields, expected_batches):
    assert schema == pa.schema([
        pa.field(field, TYPES[kind][0], nullable=nullable)
        for field, nullable, kind in fields
    ])
    for batch, expected in zip(batches, expected_batches, strict=True):
        batch.validate(full=True)
        assert batch.num_rows == len(expected)
        rows = [tuple(column[row].as_py() for column in batch.columns)
                for row in range(batch.num_rows)]
        assert rows == expected


def file_footer_start(source):
    assert source[:8] == b"ARROW1\0\0" and source[-6:] == b"ARROW1"
    size = int.from_bytes(source[-10:-6], "little", signed=True)
    start = len(source) - 10 - size
    assert 0 < size and 8 < start and start % 8 == 0
    assert source[start - 8:start] == b"\xff" * 4 + b"\0" * 4
    return start


def check_ipc(directory, name, fields, expected_batches, files):
    suffix = "arrow" if files else "arrows"
    source = (directory / f"{name}.{suffix}").read_bytes()
    if files:
        file_footer_start(source)
        with pa.ipc.open_file(source) as reader:
            batches = (reader.get_batch(i) for i in range(reader.num_record_batches))
            check_batches(reader.schema, batches, fields, expected_batches)
    else:
        assert len(source) % 8 == 0
        assert source[:4] == b"\xff" * 4 and source[-8:] == b"\xff" * 4 + b"\0" * 4
        with pa.ipc.open_stream(source) as reader:
            check_batches(reader.schema, reader, fields, expected_batches)
    kind = "file" if files else "stream"
    print(f"{name}: batch row counts {[len(rows) for rows in expected_batches]}, "
          f"{len(source)} {kind} bytes, SHA-256 {hashlib.sha256(source).hexdigest()}")


def table_slot(data, table, slot):
    vtable = table - struct.unpack_from("<i", data, table)[0]
    entry = 4 + 2 * slot
    if entry >= struct.unpack_from("<H", data, vtable)[0]:
        return None
    offset = struct.unpack_from("<H", data, vtable + entry)[0]
    return table + offset if offset else None


def reference(data, offset):
    return offset + struct.unpack_from("<I", data, offset)[0]


def footer_blocks(data, footer_start, slot):
    root = reference(data, footer_start)
    vector = reference(data, table_slot(data, root, slot))
    count = struct.unpack_from("<I", data, vector)[0]
    return [struct.unpack_from("<qi4xq", data, vector + 4 + 24 * i) for i in range(count)]


def message_payload(metadata):
    return reference(metadata, table_slot(metadata, reference(metadata, 0), 2))


def dictionary_flag(metadata):
    flag = table_slot(metadata, message_payload(metadata), 2)
    return 0 if flag is None else metadata[flag]


def schema_features(metadata):
    slot = table_slot(metadata, message_payload(metadata), 3)
    if slot is None:
        return []
    vector = reference(metadata, slot)
    count = struct.unpack_from("<I", metadata, vector)[0]
    return [struct.unpack_from("<q", metadata, vector + 4 + 8 * i)[0] for i in range(count)]


def dictionary_field(label, nullable, ordered):
    return pa.field(label, pa.dictionary(pa.int32(), pa.string(), ordered=ordered), nullable=nullable)


def dictionary_schema(field):
    return pa.schema([dictionary_field(*field)])


def check_dictionary_batch(batch, dictionary, indices, values):
    batch.validate(full=True)
    column = batch.column(0)
    assert column.dictionary.to_pylist() == dictionary
    assert column.indices.to_pylist() == indices and column.to_pylist() == values


def check_dictionary_file(directory, name, sha256, field, dictionary, batches, deltas=0):
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == sha256, (name, digest)
    start = file_footer_start(source)
    messages = list(pa.ipc.MessageReader.open_stream(source[8:start]))
    kinds = ["schema"] + ["dictionary"] * (1 + deltas) + ["record batch"] * len(batches)
    assert [message.type for message in messages] == kinds
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    dictionaries, records, flags = [], [], []
    offset = 8
    for message in messages:
        metadata = message.metadata.to_pybytes()
        body_length = 0 if message.body is None else message.body.size
        block = (offset, 8 + len(metadata), body_length)
        offset += block[1] + block[2]
        if message.type == "dictionary":
            dictionaries.append(block)
            flags.append(dictionary_flag(metadata))
        elif message.type == "record batch":
            records.append(block)
    assert offset + 8 == start
    assert flags == [0] + [1] * deltas
    assert footer_blocks(source, start, 2) == dictionaries
    assert footer_blocks(source, start, 3) == records
    schema = dictionary_schema(field)
    with pa.ipc.open_file(source) as reader:
        assert reader.schema == schema and reader.num_record_batches == len(batches)
        for ordinal, (indices, values) in enumerate(batches):
            check_dictionary_batch(reader.get_batch(ordinal), dictionary, indices, values)
        if not batches:
            table = reader.read_all()
            assert table.schema == schema and table.num_rows == 0 and table.column(0).num_chunks == 0
    print(f"{name}: {deltas} deltas, {len(batches)} indexed batches, {len(source)} file bytes, SHA-256 {digest}")


def check_dictionary_stream(directory, name, sha256, field, kinds, batches, flags=(0, 1, 1), features=()):
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == sha256, (name, digest)
    assert source[:4] == b"\xff" * 4 and source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == kinds
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    observed_flags = [
        dictionary_flag(message.metadata.to_pybytes()) for message in messages if message.type == "dictionary"
    ]
    assert observed_flags == list(flags)
    assert schema_features(messages[0].metadata.to_pybytes()) == list(features)
    extent = sum(8 + m.metadata.size + (0 if m.body is None else m.body.size) for m in messages)
    assert extent + 8 == len(source)
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == dictionary_schema(field)
        observed = list(reader)
    # Retain the early batches through EOS and check each original dictionary.
    for batch, expected in zip(observed, batches, strict=True):
        check_dictionary_batch(batch, *expected)
    print(f"{name}: {sum(flags)} deltas, {len(flags) - 1 - sum(flags)} replacements, "
          f"{len(batches)} batches, {len(source)} stream bytes, SHA-256 {digest}")
    return source, messages


def dictionary_id(metadata, table):
    slot = table_slot(metadata, table, 0)
    return 0 if slot is None else struct.unpack_from("<q", metadata, slot)[0]


def schema_dictionary_tables(metadata):
    vector = reference(metadata, table_slot(metadata, message_payload(metadata), 1))
    count = struct.unpack_from("<I", metadata, vector)[0]
    fields = [reference(metadata, vector + 4 + 4 * index) for index in range(count)]
    dictionaries = [table_slot(metadata, field, 4) for field in fields]
    return [None if slot is None else reference(metadata, slot) for slot in dictionaries]


def schema_dictionary_ids(metadata):
    return [None if table is None else dictionary_id(metadata, table)
            for table in schema_dictionary_tables(metadata)]


def schema_dictionary_index_types(metadata):
    types = []
    for table in schema_dictionary_tables(metadata):
        if table is None:
            continue
        integer = reference(metadata, table_slot(metadata, table, 1))
        bits = struct.unpack_from("<i", metadata, table_slot(metadata, integer, 0))[0]
        signed = table_slot(metadata, integer, 1)
        types.append((bits, 0 if signed is None else metadata[signed]))
    return types


def check_dictionary_list_stream(directory, name, sha256, ids, base_order, fields, bases, batches):
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == sha256, (name, digest)
    assert source[:4] == b"\xff" * 4 and source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [m.type for m in messages] == ["schema"] + ["dictionary"] * len(ids) + ["record batch"] * len(batches)
    assert all(m.metadata_version == pa.ipc.MetadataVersion.V5 for m in messages)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == ids and schema_features(schema) == []
    metadata = [m.metadata.to_pybytes() for m in messages[1:1 + len(ids)]]
    assert [dictionary_flag(data) for data in metadata] == [0] * len(ids)
    assert [dictionary_id(data, message_payload(data)) for data in metadata] == base_order
    assert sum(8 + m.metadata.size + m.body.size for m in messages) + 8 == len(source)
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == pa.schema([dictionary_field(*field) for field in fields])
        for batch, expected in zip(reader, batches, strict=True):
            batch.validate(full=True)
            for column, base, (indices, values) in zip(batch.columns, bases, expected, strict=True):
                assert column.dictionary.to_pylist() == base
                assert column.indices.to_pylist() == indices
                assert column.to_pylist() == values
    print(f"{name}: base IDs {base_order}, {len(batches)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_dictionary_stream(directory):
    name = "mixed-int32-dictionary-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "c3031d6528173fa66844cb10094a2448763f0d9558ff253986ed63e4160befed", (name, digest)
    expected = [
        [[-2147483648, None, -1], ([2, 1, None], ["", None, None]),
         [0, 4, 2147483647], ([1, None, 0], ["東京", None, "雪"])],
        [[], ([], []), [], ([], [])],
        [[None, -42], ([0, 2], ["é", ""]), [-5, 5], ([0, 1], ["雪", "東京"])],
    ]
    schema = pa.schema([
        pa.field("offset", pa.int32()), dictionary_field("état", True, True),
        pa.field("count", pa.int32(), nullable=False), dictionary_field("place", True, False),
    ])
    assert source[:4] == b"\xff" * 4 and source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == [
        "schema", "dictionary", "dictionary", "record batch", "record batch", "record batch",
    ]
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    assert sum(8 + message.metadata.size + message.body.size for message in messages) + 8 == len(source)
    metadata = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(metadata) == [None, 7, None, 2] and schema_features(metadata) == []
    bases = [message.metadata.to_pybytes() for message in messages[1:3]]
    assert [dictionary_id(data, message_payload(data)) for data in bases] == [2, 7]
    assert [dictionary_flag(data) for data in bases] == [0, 0]
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, (plain, labels, required, places) in zip(reader, expected, strict=True):
            batch.validate(full=True)
            assert batch.column(0).to_pylist() == plain and batch.column(2).to_pylist() == required
            for position, dictionary, (indices, values) in [
                (1, ["é", None, ""], labels), (3, ["雪", "東京"], places),
            ]:
                column = batch.column(position)
                assert column.dictionary.to_pylist() == dictionary
                assert column.indices.to_pylist() == indices and column.to_pylist() == values
    print(f"{name}: base IDs [2, 7], {len(expected)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def mixed_utf8_writer_case():
    schema = pa.schema([
        pa.field("label", pa.string()), dictionary_field("fruit", True, True),
        pa.field("count", pa.int32()), pa.field("note", pa.string(), nullable=False),
        dictionary_field("port", False, False), pa.field("required", pa.int32(), nullable=False),
    ])
    supplied = [
        [["", None, "α", "🍐"], [2, None, 1, 0], [-1, None, 17, -2147483648],
         ["雪", "", "東京", "é"], [1, 0, 1, 0], [0, -8, 12, 2147483647]],
        [[], [], [], [], [], []],
        [[None, "été"], [0, 2], [7, -10], ["", "β"], [1, 0], [9, 0]],
    ]
    dictionaries = {1: ["été", None, "🍐"], 4: ["雪", "Paris"]}
    return schema, supplied, dictionaries


def check_mixed_utf8_writer_batch(batch, columns, dictionaries):
    batch.validate(full=True)
    for position, (column, cells) in enumerate(zip(batch.columns, columns, strict=True)):
        if position in dictionaries:
            base = dictionaries[position]
            assert column.dictionary.to_pylist() == base
            assert column.indices.to_pylist() == cells
            cells = [None if index is None else base[index] for index in cells]
        assert column.to_pylist() == cells


def check_mixed_utf8_dictionary_stream(directory):
    name = "mixed-utf8-int32-dictionary-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "acaabcdfed557a56425eb2ab1e6a7df05aaf7fd7f2894d2e19e53839bebc3af9", (name, digest)
    schema, supplied, dictionaries = mixed_utf8_writer_case()
    assert source[:4] == b"\xff" * 4 and source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == [
        "schema", "dictionary", "dictionary", "record batch", "record batch", "record batch",
    ]
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    assert sum(8 + message.metadata.size + message.body.size for message in messages) + 8 == len(source)
    metadata = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(metadata) == [None, 17, None, None, 2, None]
    assert schema_features(metadata) == []
    bases = [message.metadata.to_pybytes() for message in messages[1:3]]
    assert [dictionary_id(data, message_payload(data)) for data in bases] == [2, 17]
    assert [dictionary_flag(data) for data in bases] == [0, 0]
    for message in messages[3:]:
        metadata = message.metadata.to_pybytes()
        record = message_payload(metadata)
        nodes = reference(metadata, table_slot(metadata, record, 1))
        buffers = reference(metadata, table_slot(metadata, record, 2))
        assert struct.unpack_from("<I", metadata, nodes) == (6,)
        assert struct.unpack_from("<I", metadata, buffers) == (14,)
        assert table_slot(metadata, record, 3) is None
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, expected_columns in zip(reader, supplied, strict=True):
            check_mixed_utf8_writer_batch(batch, expected_columns, dictionaries)
    print(f"{name}: base IDs [2, 17], {len(supplied)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_index_batch(actual, expected, dictionary_positions):
    actual.validate(full=True)
    assert actual.equals(expected)
    for position in dictionary_positions:
        assert actual[position].dictionary.equals(expected[position].dictionary)
        assert actual[position].indices.equals(expected[position].indices)


def check_mixed_index_record_wire(message, rows, bitmap_widths, field_count=6, buffer_count=13):
    metadata = message.metadata.to_pybytes()
    record = message_payload(metadata)
    nodes = reference(metadata, table_slot(metadata, record, 1))
    buffers = reference(metadata, table_slot(metadata, record, 2))
    assert struct.unpack_from("<I", metadata, nodes) == (field_count,)
    assert struct.unpack_from("<I", metadata, buffers) == (buffer_count,)
    assert table_slot(metadata, record, 3) is None
    for bitmap, width in bitmap_widths:
        at = buffers + 4 + bitmap * 16
        validity_offset, validity_len, data_offset, data_len = struct.unpack_from("<qqqq", metadata, at)
        assert validity_offset % 8 == data_offset % 8 == 0
        assert validity_len == (rows + 7) // 8
        assert data_len == width * rows


def check_mixed_signed_dictionary_stream(directory):
    name = "mixed-signed-dictionary-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "32b1707955c9bd112a310c49ba2ea66c28c9a1085e83284f80695a7863db5207", (name, digest)
    producer = HERE / "dictionary" / "mixed-signed-dictionary-indices.arrows"
    with pa.ipc.open_stream(producer.read_bytes()) as original, pa.ipc.open_stream(source) as reader:
        assert reader.schema == original.schema
        expected = list(original)
        for actual, batch in zip(reader, expected, strict=True):
            check_mixed_index_batch(actual, batch, (1, 3, 4, 5))

    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == ["schema"] + ["dictionary"] * 4 + ["record batch"] * 3
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    assert sum(8 + message.metadata.size + message.body.size for message in messages) + 8 == len(source)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == [None, 0, None, 1, 2, 3] and schema_features(schema) == []
    bases = [message.metadata.to_pybytes() for message in messages[1:5]]
    assert [dictionary_id(data, message_payload(data)) for data in bases] == [3, 1, 0, 2]
    assert [dictionary_flag(data) for data in bases] == [0] * 4
    for message, batch in zip(messages[5:], expected, strict=True):
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 8), (9, 2), (11, 4)])
    print(f"{name}: base IDs [3, 1, 0, 2], {len(expected)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_integer_dictionary_stream(directory):
    name = "mixed-integer-dictionary-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "476584b7952b539c49f9a522d178de8eabfae779f06e0c300f45ad81a615339d", (name, digest)
    producer = HERE / "dictionary" / "mixed-integer-dictionary-indices.arrows"
    with pa.ipc.open_stream(producer.read_bytes()) as original, pa.ipc.open_stream(source) as reader:
        assert reader.schema == original.schema
        assert [reader.schema[position].type.index_type for position in (1, 3, 4, 5, 6)] == [
            pa.uint8(), pa.uint64(), pa.uint16(), pa.uint32(), pa.int8(),
        ]
        expected = list(original)
        batches = list(reader)
        for actual, batch in zip(batches, expected, strict=True):
            check_mixed_index_batch(actual, batch, (1, 3, 4, 5, 6))
        assert batches[0][1].indices[0].as_py() == 128
        assert batches[0][1][0].as_py() == "high bit"

    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == ["schema"] + ["dictionary"] * 5 + ["record batch"] * 3
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    assert sum(8 + message.metadata.size + message.body.size for message in messages) + 8 == len(source)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == [None, 0, None, 1, 2, 3, 4] and schema_features(schema) == []
    assert schema_dictionary_index_types(schema) == [(8, 0), (64, 0), (16, 0), (32, 0), (8, 1)]
    bases = [message.metadata.to_pybytes() for message in messages[1:6]]
    assert [dictionary_id(data, message_payload(data)) for data in bases] == [4, 1, 0, 3, 2]
    assert [dictionary_flag(data) for data in bases] == [0] * 5
    for message, batch in zip(messages[6:], expected, strict=True):
        check_mixed_index_record_wire(message, batch.num_rows,
                                      [(3, 1), (7, 8), (9, 2), (11, 4), (13, 1)], 7, 15)
    print(f"{name}: base IDs [4, 1, 0, 3, 2], {len(expected)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_dictionary_value_schema(schema):
    assert schema[1].type == pa.dictionary(pa.uint8(), pa.int32())
    assert schema[3].type == pa.dictionary(pa.int16(), pa.string())
    assert not schema[3].nullable


def check_mixed_dictionary_value_nulls(batch):
    numeric, text = batch[1], batch[3]
    assert numeric.dictionary.to_pylist() == [-2147483648, None, 2147483647, -7]
    assert numeric.indices.to_pylist() == [0, 1, None, 2, 3]
    assert numeric.to_pylist() == [-2147483648, None, None, 2147483647, -7]
    assert numeric.null_count == 1 and text.null_count == 0
    assert text.indices[0].as_py() == 1 and text[0].as_py() is None


def check_typed_dictionary_wire(message, identifier, rows, bitmap, sizes, *, nulls=1, delta=0):
    metadata = message.metadata.to_pybytes()
    dictionary = message_payload(metadata)
    assert dictionary_id(metadata, dictionary) == identifier and dictionary_flag(metadata) == delta
    record = reference(metadata, table_slot(metadata, dictionary, 1))
    nodes = reference(metadata, table_slot(metadata, record, 1))
    buffers = reference(metadata, table_slot(metadata, record, 2))
    assert struct.unpack_from("<Iqq", metadata, nodes) == (1, rows, nulls)
    assert struct.unpack_from("<I", metadata, buffers) == (len(sizes),)
    descriptors = [struct.unpack_from("<qq", metadata, buffers + 4 + 16 * i) for i in range(len(sizes))]
    assert [size for _, size in descriptors] == list(sizes)
    assert all(offset % 8 == 0 and offset + size <= message.body.size for offset, size in descriptors)
    if bitmap is None:
        assert descriptors[0][1] == 0
    else:
        assert message.body.to_pybytes()[descriptors[0][0]] == bitmap


def check_mixed_dictionary_values_stream(directory):
    name = "mixed-dictionary-values-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "c3d602a971b5a9d8920737f3a7ffae4d04897b1340de3ac5274ef885d18f7d9c", (name, digest)
    producer = HERE / "dictionary" / "mixed-dictionary-values.arrows"
    with pa.ipc.open_stream(producer.read_bytes()) as original, pa.ipc.open_stream(source) as reader:
        assert reader.schema == original.schema
        check_mixed_dictionary_value_schema(reader.schema)
        batches = list(reader)
        for actual, expected in zip(batches, original, strict=True):
            check_mixed_index_batch(actual, expected, (1, 3))
        check_mixed_dictionary_value_nulls(batches[0])

    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [message.type for message in messages] == ["schema", "dictionary", "dictionary", "record batch", "record batch"]
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    assert sum(8 + message.metadata.size + message.body.size for message in messages) + 8 == len(source)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == [None, 0, None, 1] and schema_features(schema) == []
    assert schema_dictionary_index_types(schema) == [(8, 0), (16, 1)]
    for message, identifier, rows, bitmap, sizes in zip(
        messages[1:3], (1, 0), (3, 4), (0b101, 0b1101), ((1, 16, 2), (1, 16)), strict=True,
    ):
        check_typed_dictionary_wire(message, identifier, rows, bitmap, sizes)
    for message, batch in zip(messages[3:], batches, strict=True):
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 2)], 4, 9)
    print(f"{name}: typed bases [1, 0], {len(batches)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_dictionary_value_delta_stream(directory):
    name = "mixed-dictionary-value-delta-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "100c5c044cf437b5fd8927d59a2d387d3459ade6ccdef7977e2de77e4d40567e", (name, digest)
    producer = HERE / "dictionary" / "mixed-dictionary-value-deltas.arrows"
    with pa.ipc.open_stream(source) as reader, pa.ipc.open_stream(producer.read_bytes()) as original:
        assert reader.schema == original.schema
        check_mixed_dictionary_value_schema(reader.schema)
        batches = list(reader)
        assert len(batches) == 3
        for actual, expected in zip(batches, original, strict=True):
            check_mixed_index_batch(actual, expected, (1, 3))
        first = batches[0]
        assert first[1].indices.to_pylist() == [0, 1, None]
        assert first[1].to_pylist() == [-2147483648, None, None]
        assert first[1].null_count == 1 and first[3].null_count == 0
        assert first[3].indices[0].as_py() == 1 and first[3][0].as_py() is None
        assert batches[1][1].dictionary.to_pylist() == [-2147483648, None, 2147483647, None, -7]
        assert batches[1][3].dictionary.to_pylist() == ["é", None]
        assert batches[2][3].dictionary.to_pylist() == ["é", None, "", "雪"]

    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [m.type for m in messages] == [
        "schema", "dictionary", "dictionary", "record batch",
        "dictionary", "record batch", "dictionary", "record batch",
    ]
    assert all(m.metadata_version == pa.ipc.MetadataVersion.V5 for m in messages)
    assert sum(8 + m.metadata.size + m.body.size for m in messages) + 8 == len(source)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == [None, 0, None, 1] and schema_features(schema) == []
    assert schema_dictionary_index_types(schema) == [(8, 0), (16, 1)]
    check_typed_dictionary_wire(messages[1], 1, 2, 0b01, (1, 12, 2))
    check_typed_dictionary_wire(messages[2], 0, 2, 0b01, (1, 8))
    check_typed_dictionary_wire(messages[4], 0, 3, 0b101, (1, 12), delta=1)
    check_typed_dictionary_wire(messages[6], 1, 2, 0b11, (1, 12, 3), nulls=0, delta=1)
    for message, batch in zip(messages[3::2], batches, strict=True):
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 2)], 4, 9)
    print(f"{name}: typed appends [0, 1], {len(batches)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_mixed_dictionary_value_replacement_stream(directory):
    name = "mixed-dictionary-value-replacement-writer"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "7942068d81bbd43502780eb75befa424e1313997478c781f26a67a94bbffc0a0", (name, digest)
    producer = HERE / "dictionary" / "mixed-dictionary-value-replacements.arrows"
    with pa.ipc.open_stream(source) as reader, pa.ipc.open_stream(producer.read_bytes()) as original:
        assert reader.schema == original.schema
        check_mixed_dictionary_value_schema(reader.schema)
        batches = list(reader)
        assert len(batches) == 5
        for actual, expected in zip(batches, original, strict=True):
            check_mixed_index_batch(actual, expected, (1, 3))
        assert batches[0][1].indices.to_pylist() == [2, 1, None, 0]
        assert batches[0][1].to_pylist() == [7, None, None, -2147483648]
        assert batches[0][1].null_count == 1 and batches[0][3].null_count == 0
        assert batches[0][3].indices[0].as_py() == 1 and batches[0][3][0].as_py() is None
        assert batches[1][1].dictionary.to_pylist() == [2147483647, None]
        assert batches[1][3].dictionary.to_pylist() == ["é", None, "old"]
        assert batches[2][3].dictionary.to_pylist() == ["雪", None]
        assert batches[3][1].dictionary.to_pylist() == [2147483647, None, -7]
        assert batches[4][1].dictionary.to_pylist() == []

    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [m.type for m in messages] == [
        "schema", "dictionary", "dictionary", "record batch", "dictionary", "record batch",
        "dictionary", "record batch", "dictionary", "record batch", "dictionary", "record batch",
    ]
    assert all(m.metadata_version == pa.ipc.MetadataVersion.V5 for m in messages)
    assert sum(8 + m.metadata.size + m.body.size for m in messages) + 8 == len(source)
    schema = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema) == [None, 0, None, 1] and schema_features(schema) == [1]
    assert schema_dictionary_index_types(schema) == [(8, 0), (16, 1)]
    layouts = [
        (1, 0, 3, 0b101, (1, 16, 5), 1), (0, 0, 3, 0b101, (1, 12), 1),
        (0, 0, 2, 0b01, (1, 8), 1), (1, 0, 2, 0b01, (1, 12, 3), 1),
        (0, 1, 1, 0b1, (1, 4), 0), (0, 0, 0, None, (0, 0), 0),
    ]
    updates = [message for message in messages if message.type == "dictionary"]
    for message, (id_, delta, rows, bitmap, sizes, nulls) in zip(updates, layouts, strict=True):
        check_typed_dictionary_wire(message, id_, rows, bitmap, sizes, nulls=nulls, delta=delta)
    for message, batch in zip(messages[3::2], batches, strict=True):
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 2)], 4, 9)
    print(f"{name}: typed replacements and append, {len(batches)} batches, {len(source)} stream bytes, SHA-256 {digest}")


def check_dictionary_list_file_wire(source, ids, expected_headers, count):
    footer = file_footer_start(source)
    messages = list(pa.ipc.MessageReader.open_stream(source[8:footer]))
    assert [message.type for message in messages] == [
        "schema", *["dictionary"] * len(expected_headers), *["record batch"] * count,
    ]
    assert all(message.metadata_version == pa.ipc.MetadataVersion.V5 for message in messages)
    schema_metadata = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(schema_metadata) == ids and schema_features(schema_metadata) == []
    footer_root = reference(source, footer)
    footer_schema = reference(source, table_slot(source, footer_root, 1))
    assert source[footer_schema - 8:-10] == schema_metadata[message_payload(schema_metadata) - 8:]

    dictionaries, records, headers = [], [], []
    offset = 8
    for message in messages:
        metadata = message.metadata.to_pybytes()
        body = 0 if message.body is None else message.body.size
        block = (offset, 8 + len(metadata), body)
        assert struct.unpack_from("<II", source, offset) == (0xFFFFFFFF, len(metadata))
        offset += block[1] + body
        if message.type == "dictionary":
            dictionaries.append(block)
            headers.append((dictionary_id(metadata, message_payload(metadata)), dictionary_flag(metadata)))
        elif message.type == "record batch":
            records.append(block)
    assert offset + 8 == footer
    assert headers == expected_headers
    assert footer_blocks(source, footer, 2) == dictionaries
    assert footer_blocks(source, footer, 3) == records

    return footer


def check_dictionary_list_file_rows(source, fields, dictionaries, batches):
    with pa.ipc.open_file(source) as reader:
        assert reader.schema == pa.schema([dictionary_field(*field) for field in fields])
        assert reader.num_record_batches == len(batches)
        for ordinal in reversed(range(len(batches))):
            batch = reader.get_batch(ordinal)
            batch.validate(full=True)
            assert [column.dictionary.to_pylist() for column in batch.columns] == dictionaries
            assert [column.indices.to_pylist() for column in batch.columns] == [indices for indices, _ in batches[ordinal]]
            assert [column.to_pylist() for column in batch.columns] == [values for _, values in batches[ordinal]]
        assert [column.to_pylist() for column in reader.read_all().columns] == [
            [value for batch in batches for value in batch[column][1]] for column in range(len(fields))
        ]


def check_many_dictionary_file(directory):
    name = "dictionary-file-many"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "d5700502560846a132d94b33a7468d780d38e2cc14f0e7d81c4f8f37a650bd3d", (name, digest)
    ids = [7, 42, 9, 5]
    batches = MANY_DICTIONARY_BATCHES
    fields = [("fruit", True, True), *MANY_DICTIONARY_FIELDS[1:]]
    check_dictionary_list_file_wire(source, ids, [(id_, 0) for id_ in ids], len(batches))
    check_dictionary_list_file_rows(source, fields, MANY_DICTIONARY_BASES, batches)
    print(f"{name}: full bases {ids}, ordered and indexed batches, {len(source)} file bytes, SHA-256 {digest}")


def check_mixed_utf8_dictionary_file(directory):
    name = "mixed-utf8-int32-dictionary-writer"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "105378999fdff75b86939ad7a81e38582a31fa93e1a8d9a4bd191e3c30039173", (name, digest)
    stream_schema, stream_columns, stream_dictionaries = mixed_utf8_writer_case()
    order = [1, 0, 2, 4, 3, 5]
    schema = pa.schema([stream_schema[index] for index in order])
    supplied = [[batch[index] for index in order] for batch in stream_columns]
    dictionaries = {new: stream_dictionaries[old] for new, old in enumerate(order)
                    if old in stream_dictionaries}
    check_dictionary_list_file_wire(source, [17, None, None, 2, None, None], [(17, 0), (2, 0)], len(supplied))
    with pa.ipc.open_file(source) as reader:
        assert reader.schema == schema and reader.num_record_batches == len(supplied)
        for ordinal in reversed(range(len(supplied))):
            check_mixed_utf8_writer_batch(reader.get_batch(ordinal), supplied[ordinal], dictionaries)
        expected = [[cell for batch in supplied for cell in batch[position]] for position in range(len(schema))]
        for position, base in dictionaries.items():
            expected[position] = [None if index is None else base[index] for index in expected[position]]
        assert [column.to_pylist() for column in reader.read_all().columns] == expected
    print(f"{name}: full bases [17, 2], {len(supplied)} indexed batches, {len(source)} file bytes, SHA-256 {digest}")


def check_mixed_index_file_batches(source, producer, order):
    with pa.ipc.open_file(producer) as original:
        schema = pa.schema([original.schema[position] for position in order])
        expected = []
        for ordinal in range(original.num_record_batches):
            original_batch = original.get_batch(ordinal)
            expected.append(pa.RecordBatch.from_arrays([original_batch[position] for position in order],
                                                       schema=schema))

    dictionaries = [position for position, field in enumerate(schema) if pa.types.is_dictionary(field.type)]
    with pa.ipc.open_file(source) as reader:
        assert reader.schema == schema and reader.num_record_batches == len(expected)
        for ordinal in reversed(range(len(expected))):
            check_mixed_index_batch(reader.get_batch(ordinal), expected[ordinal], dictionaries)
        assert reader.read_all().equals(pa.Table.from_batches(expected, schema=schema))
    return expected


def check_mixed_signed_dictionary_file(directory):
    name = "mixed-signed-dictionary-writer"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "0ca111cf6d43e889ede8b3c7bffe9bc485e12396da2211aa49e013eb76e878e8", (name, digest)
    producer = HERE / "dictionary" / "file-mixed-signed-dictionary-indices.arrow"
    expected = check_mixed_index_file_batches(source, producer, [4, 0, 1, 2, 5, 3])
    ids = [2, None, 0, None, 3, 1]
    footer = check_dictionary_list_file_wire(source, ids, [(id_, 0) for id_ in (2, 0, 3, 1)], len(expected))
    for (offset, metadata_bytes, body_bytes), batch in zip(footer_blocks(source, footer, 3), expected, strict=True):
        message = pa.ipc.read_message(source[offset:offset + metadata_bytes + body_bytes])
        check_mixed_index_record_wire(message, batch.num_rows, [(0, 2), (5, 1), (9, 4), (11, 8)])
    print(f"{name}: full bases [2, 0, 3, 1], {len(expected)} indexed batches, "
          f"{len(source)} file bytes, SHA-256 {digest}")


def check_mixed_integer_dictionary_file(directory):
    name = "mixed-integer-dictionary-writer"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "53eda3a2d4fe4ec45210c81b54b1e13a4487f9cb130a3717111bc68a54ace382", (name, digest)
    producer = HERE / "dictionary" / "file-mixed-integer-dictionary-indices.arrow"
    expected = check_mixed_index_file_batches(source, producer, [4, 0, 1, 2, 5, 6, 3])
    ids = [2, None, 0, None, 3, 4, 1]
    base_order = [2, 0, 3, 4, 1]
    footer = check_dictionary_list_file_wire(source, ids, [(id_, 0) for id_ in base_order], len(expected))
    schema = pa.ipc.read_message(source[8:footer]).metadata.to_pybytes()
    assert schema_dictionary_index_types(schema) == [(16, 0), (8, 0), (32, 0), (8, 1), (64, 0)]
    with pa.ipc.open_file(source) as reader:
        small = reader.get_batch(0)[2]
        assert small.indices.type == pa.uint8() and small.indices[0].as_py() == 128
        assert small[0].as_py() == "high bit"
    for (offset, metadata_bytes, body_bytes), batch in zip(footer_blocks(source, footer, 3), expected, strict=True):
        message = pa.ipc.read_message(source[offset:offset + metadata_bytes + body_bytes])
        check_mixed_index_record_wire(message, batch.num_rows,
                                     [(0, 2), (5, 1), (9, 4), (11, 1), (13, 8)], 7, 15)
    print(f"{name}: full bases {base_order}, {len(expected)} indexed batches, "
          f"{len(source)} file bytes, SHA-256 {digest}")


def check_mixed_dictionary_values_file(directory):
    name = "mixed-dictionary-values-writer"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "06c8c6a08bef7173a2584407dce86c0e526ca8b295e616254f829dbce554ff66", (name, digest)
    producer = HERE / "dictionary" / "file-mixed-dictionary-values.arrow"
    expected = check_mixed_index_file_batches(source, producer, [0, 1, 2, 3])
    with pa.ipc.open_file(source) as reader:
        check_mixed_dictionary_value_schema(reader.schema)
        check_mixed_dictionary_value_nulls(reader.get_batch(0))
    ids = [None, 0, None, 1]
    footer = check_dictionary_list_file_wire(source, ids, [(0, 0), (1, 0)], len(expected))
    schema = pa.ipc.read_message(source[8:footer]).metadata.to_pybytes()
    assert schema_dictionary_index_types(schema) == [(8, 0), (16, 1)]
    for (offset, metadata_bytes, body_bytes), identifier, rows, bitmap, sizes in zip(
        footer_blocks(source, footer, 2), (0, 1), (4, 3), (0b1101, 0b101), ((1, 16), (1, 16, 2)), strict=True,
    ):
        message = pa.ipc.read_message(source[offset:offset + metadata_bytes + body_bytes])
        check_typed_dictionary_wire(message, identifier, rows, bitmap, sizes)
    for (offset, metadata_bytes, body_bytes), batch in zip(footer_blocks(source, footer, 3), expected, strict=True):
        message = pa.ipc.read_message(source[offset:offset + metadata_bytes + body_bytes])
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 2)], 4, 9)
    print(f"{name}: typed bases [0, 1], {len(expected)} indexed batches, {len(source)} file bytes, SHA-256 {digest}")


def check_mixed_dictionary_value_delta_file(directory):
    name = "mixed-dictionary-value-delta-writer"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "99041725ce96520a6223977c30c55fce620554dfebde22b5752b2cf7259a4973", (name, digest)
    producer = HERE / "dictionary" / "file-mixed-dictionary-value-deltas.arrow"
    with pa.ipc.open_file(producer) as original, pa.ipc.open_file(source) as reader:
        assert reader.schema == original.schema and reader.num_record_batches == 4
        check_mixed_dictionary_value_schema(reader.schema)
        expected = [original.get_batch(ordinal) for ordinal in (3, 0, 2, 1)]
        for ordinal in reversed(range(len(expected))):
            check_mixed_index_batch(reader.get_batch(ordinal), expected[ordinal], (1, 3))
        assert reader.read_all().equals(pa.Table.from_batches(expected, schema=reader.schema))
        first = reader.get_batch(0)
        assert first[1].indices.to_pylist() == [4, 2] and first[1].to_pylist() == [-7, 2147483647]
        assert first[3].indices.to_pylist() == [1, 3] and first[3].to_pylist() == [None, "雪"]
        assert first[3].null_count == 0
        nullable = reader.get_batch(1)[1]
        assert nullable.indices.to_pylist() == [0, 1, None]
        assert nullable.to_pylist() == [-2147483648, None, None] and nullable.null_count == 1

    headers = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 1)]
    footer = check_dictionary_list_file_wire(source, [None, 0, None, 1], headers, len(expected))
    schema = pa.ipc.read_message(source[8:footer]).metadata.to_pybytes()
    assert schema_dictionary_index_types(schema) == [(8, 0), (16, 1)]
    layouts = [(2, 0b01, (1, 8), 1), (2, 0b01, (1, 12, 2), 1),
               (2, 0b01, (1, 8), 1), (2, 0b11, (1, 12, 3), 0), (1, 0b1, (1, 4), 0)]
    for (offset, metadata, body), (id_, delta), (rows, bitmap, sizes, nulls) in zip(
        footer_blocks(source, footer, 2), headers, layouts, strict=True,
    ):
        message = pa.ipc.read_message(source[offset:offset + metadata + body])
        check_typed_dictionary_wire(message, id_, rows, bitmap, sizes, nulls=nulls, delta=delta)
    for (offset, metadata, body), batch in zip(footer_blocks(source, footer, 3), expected, strict=True):
        message = pa.ipc.read_message(source[offset:offset + metadata + body])
        check_mixed_index_record_wire(message, batch.num_rows, [(3, 1), (7, 2)], 4, 9)
    print(f"{name}: typed appends [0, 1, 0], {len(expected)} indexed batches, {len(source)} file bytes, SHA-256 {digest}")


def check_many_dictionary_delta_file(directory):
    name = "dictionary-file-many-deltas"
    source = (directory / f"{name}.arrow").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "f650b39513cb1bfea56c35a6b1fedcc046370d8e52f0e7345f7042c048a13994", (name, digest)
    ids = [7, 42, 9]
    headers = [(7, 0), (42, 0), (9, 0), (7, 1), (42, 1), (7, 1)]
    fields = [("fruit", True, True), ("port", True, False), ("required", False, False)]
    final = [["été", "", "🍐", None, "later"], ["雪", "Oslo"], ["fixed"]]
    records = [
        [([4, 2, None, 3], ["later", "🍐", None, None]),
         ([1, 0, None, 1], ["Oslo", "雪", None, "Oslo"]), ([0] * 4, ["fixed"] * 4)],
        [([], []), ([], []), ([], [])],
        [([1, 3, 0], ["", None, "été"]), ([None, 1, 0], [None, "Oslo", "雪"]),
         ([0] * 3, ["fixed"] * 3)],
    ]
    footer = check_dictionary_list_file_wire(source, ids, headers, len(records))
    check_dictionary_list_file_rows(source, fields, final, records)
    print(f"{name}: delta IDs [7, 42, 7], {len(records)} indexed batches, {len(source)} file bytes, SHA-256 {digest}")

    # A footer-only mutation swaps the two appends of ID 7. Frame bytes and all
    # record descriptors stay fixed. Only that ID's final index mapping changes.
    root = reference(source, footer)
    vector = reference(source, table_slot(source, root, 2))
    first, last = vector + 4 + 24 * 3, vector + 4 + 24 * 5
    swapped = bytearray(source)
    swapped[first:first + 24], swapped[last:last + 24] = source[last:last + 24], source[first:first + 24]
    final_swapped = [["été", "", "later", "🍐", None], *final[1:]]
    swapped_records = [
        [(indices, [None if index is None else final_swapped[column][index] for index in indices])
         for column, (indices, _) in enumerate(record)]
        for record in records
    ]
    check_dictionary_list_file_rows(bytes(swapped), fields, final_swapped, swapped_records)
    print(f"{name}: mutated same-ID footer order changes only ID 7's indexed values")



def check_many_dictionary_delta_stream(directory):
    name = "dictionary-stream-many-interleaved"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "0536c20eab67caf7c69a8cde0c53a0e24e19d687246d112cff26b66bb08028b7", digest
    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [m.type for m in messages] == [
        "schema", "dictionary", "dictionary", "dictionary", "record batch",
        "dictionary", "record batch", "dictionary", "record batch", "record batch",
        "dictionary", "record batch",
    ]
    assert all(m.metadata_version == pa.ipc.MetadataVersion.V5 for m in messages)
    metadata = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(metadata) == [7, 42, 9] and schema_features(metadata) == []
    frames = [m.metadata.to_pybytes() for m in messages if m.type == "dictionary"]
    assert [(dictionary_id(data, message_payload(data)), dictionary_flag(data)) for data in frames] == [
        (9, 0), (7, 0), (42, 0), (7, 1), (42, 1), (7, 1),
    ]
    assert sum(8 + m.metadata.size + m.body.size for m in messages) + 8 == len(source)

    schema = pa.schema([dictionary_field("fruit", True, True), dictionary_field("port", True, False),
                        dictionary_field("required", False, False)])
    fruit, port = ["été", ""], ["雪", None]
    fruit_plus, port_plus = fruit + [None, "🍐"], port + ["Oslo"]
    fruit_more = fruit_plus + ["later"]
    expected = [
        (fruit, port, [1, None, 0], [0, 1, None], ["", None, "été"], ["雪", None, None]),
        (fruit_plus, port, [3, 2, 0, None], [1, 0, None, 0], ["🍐", None, "été", None], [None, "雪", None, "雪"]),
        (fruit_plus, port_plus, [0, 3], [2, 1], ["été", "🍐"], ["Oslo", None]),
        (fruit_plus, port_plus, [], [], [], []),
        (fruit_more, port_plus, [4, None], [2, 0], ["later", None], ["Oslo", "雪"]),
    ]
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == schema
        batches = list(reader)
    # Hold all earlier batches through EOS before checking their snapshots.
    for batch, (left, right, left_indices, right_indices, left_values, right_values) in zip(
        batches, expected, strict=True,
    ):
        batch.validate(full=True)
        assert [col.dictionary.to_pylist() for col in batch.columns] == [left, right, ["fixed"]]
        assert [col.indices.to_pylist() for col in batch.columns] == [left_indices, right_indices, [0] * len(left_indices)]
        assert [col.to_pylist() for col in batch.columns] == [left_values, right_values, ["fixed"] * len(left_indices)]
    print(f"{name}: append IDs [7, 42, 7], {len(batches)} retained snapshots, "
          f"{len(source)} stream bytes, SHA-256 {digest}")


def check_many_dictionary_replacement_stream(directory):
    name = "dictionary-stream-many-replacement"
    source = (directory / f"{name}.arrows").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    assert digest == "076a1bfe4ec06446fc9be4040e868b8ac4888422e035c74dd31920767f619c55", digest
    assert source[-8:] == b"\xff" * 4 + b"\0" * 4
    messages = list(pa.ipc.MessageReader.open_stream(source))
    assert [m.type for m in messages] == [
        "schema", "dictionary", "dictionary", "dictionary", "record batch",
        "dictionary", "record batch", "dictionary", "record batch", "dictionary", "record batch",
        "dictionary", "record batch",
    ]
    assert all(m.metadata_version == pa.ipc.MetadataVersion.V5 for m in messages)
    metadata = messages[0].metadata.to_pybytes()
    assert schema_dictionary_ids(metadata) == [7, 42, 9] and schema_features(metadata) == [1]
    frames = [m.metadata.to_pybytes() for m in messages if m.type == "dictionary"]
    assert [(dictionary_id(data, message_payload(data)), dictionary_flag(data)) for data in frames] == [
        (9, 0), (7, 0), (42, 0), (7, 0), (42, 1), (7, 1), (7, 0),
    ]
    assert sum(8 + m.metadata.size + m.body.size for m in messages) + 8 == len(source)

    schema = pa.schema([dictionary_field("fruit", True, True), dictionary_field("port", True, False),
                        dictionary_field("required", False, False)])
    fruit, port = ["old", "gone", "retired"], ["雪", "Port"]
    new_fruit, more_ports = ["new"], port + ["Oslo"]
    expected = [
        (fruit, port, [2, 0, None], [0, 1, None], ["retired", "old", None], ["雪", "Port", None]),
        (new_fruit, port, [0, None], [1, 0], ["new", None], ["Port", "雪"]),
        (new_fruit, more_ports, [0, None, 0], [2, 1, None], ["new", None, "new"], ["Oslo", "Port", None]),
        (new_fruit + [None, "🧪"], more_ports, [2, 1, 0], [2, 0, 1], ["🧪", None, "new"], ["Oslo", "雪", "Port"]),
        ([], more_ports, [None, None], [1, 2], [None, None], ["Port", "Oslo"]),
    ]
    with pa.ipc.open_stream(source) as reader:
        assert reader.schema == schema
        batches = list(reader)
    # Inspect earlier batches after the final generation and EOS have been consumed.
    for batch, (left, right, left_indices, right_indices, left_values, right_values) in zip(
        batches, expected, strict=True,
    ):
        batch.validate(full=True)
        rows = len(left_indices)
        assert [col.dictionary.to_pylist() for col in batch.columns] == [left, right, ["fixed"]]
        assert [col.indices.to_pylist() for col in batch.columns] == [left_indices, right_indices, [0] * rows]
        assert [col.to_pylist() for col in batch.columns] == [left_values, right_values, ["fixed"] * rows]
    print(f"{name}: replacements of ID 7, {len(batches)} retained snapshots, "
          f"{len(source)} stream bytes, SHA-256 {digest}")


def check_retired_index(source, messages, expected_early):
    offset = 0
    records = 0
    for message in messages:
        metadata = message.metadata.to_pybytes()
        body = offset + 8 + len(metadata)
        if message.type == "record batch":
            records += 1
            if records == 2:
                buffers = reference(metadata, table_slot(metadata, message_payload(metadata), 2))
                assert struct.unpack_from("<I", metadata, buffers)[0] == 2
                index_offset, index_bytes = struct.unpack_from("<qq", metadata, buffers + 4 + 16)
                assert index_bytes >= 4
                break
        offset = body + (0 if message.body is None else message.body.size)
    else:
        raise AssertionError("missing post-replacement record")
    mutated = bytearray(source)
    struct.pack_into("<i", mutated, body + index_offset, 2)
    digest = hashlib.sha256(mutated).hexdigest()
    assert digest == "a4bbf4138b279337f10d4a6f978ae34b332114eda3d74288b980f4814042853c"
    with pa.ipc.open_stream(bytes(mutated)) as reader:
        early = reader.read_next_batch()
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 2 (should be in [0, 0])" in str(error)
        else:
            raise AssertionError("PyArrow accepted a retired dictionary index")
    check_dictionary_batch(early, *expected_early)
    print(f"retired index: rejected after the shrinking replacement, earlier batch preserved, SHA-256 {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--streams", action="store_true", help="read complete IPC streams")
    profiles.add_argument("--files", action="store_true", help="read complete IPC files")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == PRODUCER["version"]
    assert np.__version__ == PRODUCER["numpy_version"]
    if args.streams or args.files:
        fields, mixed = CASES["mixed"]
        check_ipc(args.directory, "mixed", fields, [mixed, [], mixed], args.files)
        fields, empty = CASES["empty"]
        check_ipc(args.directory, "empty", fields, [empty], args.files)
        fields, zero_columns = CASES["zero-columns"]
        check_ipc(args.directory, "zero-columns", fields, [zero_columns, []], args.files)
        check_ipc(args.directory, "schema-only", [("", False, "utf8")], [], args.files)
        if args.files:
            for name, case in DICTIONARY_FILES.items():
                check_dictionary_file(args.directory, name, *case)
            for name, case in DICTIONARY_DELTA_FILES.items():
                check_dictionary_file(args.directory, name, *case, deltas=2)
            check_many_dictionary_file(args.directory)
            check_mixed_utf8_dictionary_file(args.directory)
            check_mixed_signed_dictionary_file(args.directory)
            check_mixed_integer_dictionary_file(args.directory)
            check_mixed_dictionary_values_file(args.directory)
            check_mixed_dictionary_value_delta_file(args.directory)
            check_many_dictionary_delta_file(args.directory)
        if args.streams:
            for name, case in DICTIONARY_STREAMS.items():
                check_dictionary_stream(args.directory, name, *case)
            for name, case in TWO_DICTIONARY_STREAMS.items():
                check_dictionary_list_stream(args.directory, name, *case)
            for name, (sha256, order) in MANY_DICTIONARY_STREAMS.items():
                check_dictionary_list_stream(
                    args.directory, name, sha256, MANY_DICTIONARY_IDS, order,
                    MANY_DICTIONARY_FIELDS, MANY_DICTIONARY_BASES, MANY_DICTIONARY_BATCHES,
                )
            check_many_dictionary_delta_stream(args.directory)
            check_many_dictionary_replacement_stream(args.directory)
            check_mixed_dictionary_stream(args.directory)
            check_mixed_utf8_dictionary_stream(args.directory)
            check_mixed_signed_dictionary_stream(args.directory)
            check_mixed_integer_dictionary_stream(args.directory)
            check_mixed_dictionary_values_stream(args.directory)
            check_mixed_dictionary_value_delta_stream(args.directory)
            check_mixed_dictionary_value_replacement_stream(args.directory)
            source, messages = check_dictionary_stream(
                args.directory, "dictionary-stream-replacement", *DICTIONARY_REPLACEMENT_STREAM,
                flags=(0, 0, 1, 0), features=(1,),
            )
            check_retired_index(source, messages, DICTIONARY_REPLACEMENT_STREAM[3][0])
    else:
        for name, (schema, expected) in CASES.items():
            check(args.directory, name, schema, expected)


if __name__ == "__main__":
    main()
