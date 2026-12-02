"""Reproduce and independently read the pinned Arrow dictionary streams and files."""

from pathlib import Path
import struct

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
        "replacement-and-delta.arrows": (
            stream(schema, [
                ([0, 2, None], ["old", "gone", "retired"]),
                ([0, None], ["néw"]),
                ([2, 1, 0], ["néw", None, "雪"]),
                ([1, 0, None], ["last", "tail"]),
            ], deltas=True),
            [["label"], [
                ["old", "retired", None], ["néw", None], ["雪", None, "néw"],
                ["tail", "last", None],
            ]],
        ),
        "int16.arrows": (stream(narrow, [([0], ["x"])]), [["label"], [["x"]]]),
    }


def check_file_replacement(source):
    reader = ipc.open_stream(source)
    output = pa.BufferOutputStream()
    try:
        with ipc.new_file(output, reader.schema) as writer:
            for batch in reader:
                writer.write_batch(batch)
    except pa.ArrowInvalid as err:
        assert "Dictionary replacement detected" in str(err), err
    else:
        raise AssertionError("PyArrow accepted replacement in an IPC file")


def two_dictionaries():
    schema = pa.schema([
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("place", pa.dictionary(pa.int32(), pa.string())),
    ])
    values = [["é", None, "pear"], ["雪", ""]]
    indices = [
        [[2, None, 1, 0], [0, 1, None, 0]],
        [[], []],
        [[0, 2], [1, 0]],
    ]
    expected = [
        [["pear", None, None, "é"], ["雪", "", None, "雪"]],
        [[], []],
        [["é", "pear"], ["", "雪"]],
    ]
    output = pa.BufferOutputStream()
    with ipc.new_stream(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False,
    )) as writer:
        for batch_indices in indices:
            arrays = [
                pa.DictionaryArray.from_arrays(
                    pa.array(column_indices, type=pa.int32()), pa.array(dictionary, type=pa.string()),
                    ordered=field.type.ordered,
                )
                for field, column_indices, dictionary in zip(schema, batch_indices, values, strict=True)
            ]
            writer.write_batch(pa.record_batch(arrays, schema=schema))
    return output.getvalue().to_pybytes(), schema, values, indices, expected


def check_two_dictionaries(regenerate):
    produced, schema, values, indices, expected = two_dictionaries()
    path = HERE / "two-dictionaries.arrows"
    if regenerate:
        path.write_bytes(produced)
    pinned = path.read_bytes()
    assert pinned == produced
    carrier = pa.BufferReader(pinned)
    messages = ipc.MessageReader.open_stream(carrier)
    ends = []
    for kind in ("schema", "dictionary", "dictionary"):
        assert messages.read_next_message().type == kind
        ends.append(carrier.tell())
    schema_end, first_end, second_end = ends
    reversed_bases = (
        pinned[:schema_end] + pinned[first_end:second_end] +
        pinned[schema_end:first_end] + pinned[second_end:]
    )
    for source in (pinned, reversed_bases):
        reader = ipc.open_stream(source)
        assert reader.schema == schema
        for batch, batch_indices, batch_values in zip(reader, indices, expected, strict=True):
            batch.validate(full=True)
            assert [col.dictionary.to_pylist() for col in batch.columns] == values
            assert [col.indices.to_pylist() for col in batch.columns] == batch_indices
            assert [col.to_pylist() for col in batch.columns] == batch_values
    print(f"{path.name}: reproduced and both base orders read by PyArrow {pa.__version__}")


def many_dictionary_case():
    schema = pa.schema([
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("place", pa.dictionary(pa.int32(), pa.string())),
        pa.field("required", pa.dictionary(pa.int32(), pa.string()), nullable=False),
        pa.field("empty", pa.dictionary(pa.int32(), pa.string())),
    ])
    values = [["é", None, "", "🍐"], ["雪", "Paris"], ["fixed"], []]
    indices = [
        [[3, None, 1, 0], [1, 0, None, 0], [0, 0, 0, 0], [None] * 4],
        [[], [], [], []],
        [[0, 2], [None, 1], [0, 0], [None, None]],
    ]
    expected = [
        [["🍐", None, None, "é"], ["Paris", "雪", None, "雪"], ["fixed"] * 4, [None] * 4],
        [[], [], [], []],
        [["é", ""], [None, "Paris"], ["fixed", "fixed"], [None, None]],
    ]
    return schema, values, indices, expected


def write_many_dictionaries(open_writer, schema, values, indices):
    output = pa.BufferOutputStream()
    with open_writer(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False,
    )) as writer:
        for batch_indices in indices:
            columns = [
                pa.DictionaryArray.from_arrays(
                    pa.array(column, type=pa.int32()), pa.array(dictionary, type=pa.string()),
                    ordered=field.type.ordered,
                )
                for column, dictionary, field in zip(batch_indices, values, schema, strict=True)
            ]
            writer.write_batch(pa.record_batch(columns, schema=schema))
    return output.getvalue().to_pybytes()


def check_many_dictionaries(regenerate):
    schema, values, indices, expected = many_dictionary_case()
    source = write_many_dictionaries(ipc.new_stream, schema, values, indices)
    carrier = pa.BufferReader(source)
    messages = ipc.MessageReader.open_stream(carrier)
    assert messages.read_next_message().type == "schema"
    start = carrier.tell()
    schema_bytes = source[:start]
    bases = []
    for _ in schema:
        assert messages.read_next_message().type == "dictionary"
        end = carrier.tell()
        bases.append(source[start:end])
        start = end
    records = source[start:]

    def stream_with_bases(frames):
        return schema_bytes + b"".join(frames) + records

    permuted = stream_with_bases(bases[i] for i in (2, 0, 3, 1))
    for filename, produced in (
        ("many-dictionaries.arrows", source),
        ("many-dictionaries-permuted.arrows", permuted),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(produced)
        pinned = path.read_bytes()
        assert pinned == produced
        with ipc.open_stream(pinned) as reader:
            assert reader.schema == schema
            for batch, batch_indices, batch_values in zip(reader, indices, expected, strict=True):
                batch.validate(full=True)
                assert [col.dictionary.to_pylist() for col in batch.columns] == values
                assert [col.indices.to_pylist() for col in batch.columns] == batch_indices
                assert [col.to_pylist() for col in batch.columns] == batch_values
        print(f"{filename}: reproduced and read by PyArrow {pa.__version__}")

    # The explicit signed ID of the second base starts at frame byte 64.
    wrong = bytearray(bases[1])
    assert struct.unpack_from("<q", wrong, 64) == (1,)
    struct.pack_into("<q", wrong, 64, 99)
    for name, frames, error_type, message in (
        ("duplicate", [bases[0], bases[0], bases[2], bases[3]], pa.ArrowKeyError, "id 1 not found"),
        ("missing", bases[:1] + bases[2:], pa.ArrowInvalid, "expected number (4)"),
        ("unknown", [bases[0], wrong, bases[2], bases[3]], pa.ArrowKeyError, "id 99"),
    ):
        try:
            with ipc.open_stream(stream_with_bases(frames)) as reader:
                list(reader)
        except error_type as error:
            assert message in str(error), error
        else:
            raise AssertionError(f"PyArrow accepted {name} base fixture")
        print(f"many-dictionaries: PyArrow rejected {name} base fixture")


def target(data, offset):
    return offset + struct.unpack_from("<I", data, offset)[0]


def table_slot(data, table, index):
    vtable = table - struct.unpack_from("<i", data, table)[0]
    position = 4 + 2 * index
    if position >= struct.unpack_from("<H", data, vtable)[0]:
        return None
    offset = struct.unpack_from("<H", data, vtable + position)[0]
    return table + offset if offset else None


def dictionary_header(metadata):
    payload = target(metadata, table_slot(metadata, target(metadata, 0), 2))
    identifier, delta = table_slot(metadata, payload, 0), table_slot(metadata, payload, 2)
    return (
        0 if identifier is None else struct.unpack_from("<q", metadata, identifier)[0],
        False if delta is None else bool(metadata[delta]),
    )


def file_block_vectors(source):
    assert source[:8] == b"ARROW1\0\0" and source[-6:] == b"ARROW1"
    footer = len(source) - 10 - struct.unpack_from("<i", source, len(source) - 10)[0]
    table = target(source, footer)
    vectors = [target(source, table_slot(source, table, ordinal)) for ordinal in (2, 3)]

    def blocks(vector):
        count, = struct.unpack_from("<I", source, vector)
        return [struct.unpack_from("<qi4xq", source, vector + 4 + 24 * i) for i in range(count)]

    return footer, vectors, [blocks(vector) for vector in vectors]


def relocate_file(source, physical_order, dictionary_order, record_order):
    footer, vectors, _ = file_block_vectors(source)
    assert source[footer - 8:footer] == b"\xff" * 4 + b"\0" * 4
    physical = bytearray(source[:min(block[0] for block in physical_order)])
    relocated = {}
    for block in physical_order:
        offset, metadata, body = block
        relocated[block] = (len(physical), metadata, body)
        physical.extend(source[offset:offset + metadata + body])
    assert len(physical) == footer - 8
    reordered = physical + source[footer - 8:]
    for vector, blocks in zip(vectors, (dictionary_order, record_order), strict=True):
        for slot, block in enumerate(blocks):
            struct.pack_into("<qi4xq", reordered, vector + 4 + 24 * slot, *relocated[block])
    return bytes(reordered)


def check_many_dictionary_file(regenerate):
    schema, values, indices, expected = many_dictionary_case()
    source = write_many_dictionaries(ipc.new_file, schema, values, indices)
    _, _, (bases, records) = file_block_vectors(source)
    assert len(bases) == 4 and len(records) == 3
    for id_, (offset, metadata, _) in enumerate(bases):
        assert dictionary_header(source[offset + 8:offset + metadata]) == (id_, False)

    # Move complete frames, then rewrite both footer vectors independently of
    # physical order. The first physical record now precedes every dictionary.
    physical_order = [records[0], bases[2], bases[0], records[1], bases[3], records[2], bases[1]]
    base_order = [1, 3, 0, 2]
    record_order = [2, 0, 1]
    reordered = relocate_file(source, physical_order, [bases[i] for i in base_order],
                              [records[i] for i in record_order])

    for filename, produced, order in (
        ("file-many-dictionaries.arrow", source, range(3)),
        ("file-many-dictionaries-reordered.arrow", reordered, record_order),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(produced)
        pinned = path.read_bytes()
        assert pinned == produced, filename
        with ipc.open_file(pinned) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for i in reversed(range(len(order))):
                batch = reader.get_batch(i)
                batch.validate(full=True)
                assert [col.dictionary.to_pylist() for col in batch.columns] == values
                assert [col.indices.to_pylist() for col in batch.columns] == indices[order[i]]
                assert [col.to_pylist() for col in batch.columns] == expected[order[i]]
            assert [column.to_pylist() for column in reader.read_all().columns] == [
                [value for i in order for value in expected[i][column]] for column in range(len(schema))
            ]
        print(f"{filename}: reproduced and read in footer order by PyArrow {pa.__version__}")


def check_many_dictionary_delta_file(regenerate):
    schema = pa.schema([
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("port", pa.dictionary(pa.int32(), pa.string())),
        pa.field("required", pa.dictionary(pa.int32(), pa.string()), nullable=False),
    ])
    fruit, port, required = ["été", ""], ["雪"], ["fixed"]
    fruit_plus, port_plus = fruit + ["🍐"], port + ["Oslo"]
    fruit_final = fruit_plus + ["later"]
    cases = [
        ([fruit, port, required], [[1, None, 0], [0, 0, None], [0, 0, 0]]),
        ([fruit_plus, port, required], [[2, 0], [0, None], [0, 0]]),
        ([fruit_plus, port_plus, required], [[2, None], [1, 0], [0, 0]]),
        ([fruit_final, port_plus, required], [[3, 2], [1, None], [0, 0]]),
    ]
    output = pa.BufferOutputStream()
    with ipc.new_file(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False, emit_dictionary_deltas=True,
    )) as writer:
        for dictionaries, indices in cases:
            arrays = [
                pa.DictionaryArray.from_arrays(
                    pa.array(column, type=pa.int32()), pa.array(dictionary, type=pa.string()),
                    ordered=field.type.ordered,
                )
                for field, dictionary, column in zip(schema, dictionaries, indices, strict=True)
            ]
            writer.write_batch(pa.record_batch(arrays, schema=schema))
    source = output.getvalue().to_pybytes()
    _, _, (dictionaries, records) = file_block_vectors(source)
    assert len(dictionaries) == 6 and len(records) == 4

    # Relocate intact frames, then reorder both footer vectors independently.
    # In the mutated dictionary footer, ID 0's two appends trade places.
    physical = [records[3], dictionaries[5], dictionaries[1], records[0], dictionaries[4],
                dictionaries[0], records[2], dictionaries[3], dictionaries[2], records[1]]
    dictionary_order = [1, 0, 5, 2, 4, 3]
    record_order = [3, 0, 1, 2]
    reordered = relocate_file(source, physical, [dictionaries[i] for i in dictionary_order],
                              [records[i] for i in record_order])

    for filename, produced, order, final, headers in (
        ("file-many-dictionary-deltas.arrow", source, range(4), [fruit_final, port_plus, required],
         [(0, False), (1, False), (2, False), (0, True), (1, True), (0, True)]),
        ("file-many-dictionary-deltas-reordered.arrow", reordered, record_order,
         [fruit + ["later", "🍐"], port_plus, required],
         [(1, False), (0, False), (0, True), (2, False), (1, True), (0, True)]),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(produced)
        pinned = path.read_bytes()
        assert pinned == produced, filename
        _, _, (base_updates, _) = file_block_vectors(pinned)
        assert [dictionary_header(pinned[offset + 8:offset + metadata])
                for offset, metadata, _ in base_updates] == headers
        expected = [
            [[None if index is None else dictionary[index] for index in column]
             for dictionary, column in zip(final, cases[i][1], strict=True)]
            for i in order
        ]
        with ipc.open_file(pinned) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for i in reversed(range(len(order))):
                batch = reader.get_batch(i)
                batch.validate(full=True)
                assert [col.dictionary.to_pylist() for col in batch.columns] == final
                assert [col.indices.to_pylist() for col in batch.columns] == cases[order[i]][1]
                assert [col.to_pylist() for col in batch.columns] == expected[i]
            assert [column.to_pylist() for column in reader.read_all().columns] == [
                [cell for batch in expected for cell in batch[column]] for column in range(len(schema))
            ]
        print(f"{filename}: independent per-ID footer deltas and indexed readback with PyArrow {pa.__version__}")


def check_many_dictionary_deltas(regenerate):
    dtype = pa.dictionary(pa.int32(), pa.string())
    schema = pa.schema([
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("port", dtype),
        pa.field("required", dtype, nullable=False),
    ])
    fruit, port, fixed = ["été", ""], ["雪", None], ["fixed"]
    fruit_plus, port_plus = fruit + [None, "🍐"], port + ["Oslo"]
    fruit_more = fruit_plus + ["later"]
    cases = [
        ([fruit, port, fixed], [[1, None, 0], [0, 1, None], [0, 0, 0]],
         [["", None, "été"], ["雪", None, None], ["fixed"] * 3]),
        ([fruit_plus, port, fixed], [[3, 2, 0, None], [1, 0, None, 0], [0, 0, 0, 0]],
         [["🍐", None, "été", None], [None, "雪", None, "雪"], ["fixed"] * 4]),
        ([fruit_plus, port_plus, fixed], [[0, 3], [2, 1], [0, 0]],
         [["été", "🍐"], ["Oslo", None], ["fixed"] * 2]),
        ([fruit_plus, port_plus, fixed], [[], [], []], [[], [], []]),
        ([fruit_more, port_plus, fixed], [[4, None], [2, 0], [0, 0]],
         [["later", None], ["Oslo", "雪"], ["fixed"] * 2]),
    ]
    output = pa.BufferOutputStream()
    with ipc.new_stream(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False, emit_dictionary_deltas=True,
    )) as writer:
        for dictionaries, indices, _ in cases:
            columns = [
                pa.DictionaryArray.from_arrays(
                    pa.array(column, type=pa.int32()), pa.array(dictionary, type=pa.string()),
                    ordered=field.type.ordered,
                )
                for column, dictionary, field in zip(indices, dictionaries, schema, strict=True)
            ]
            writer.write_batch(pa.record_batch(columns, schema=schema))
    produced = output.getvalue().to_pybytes()
    path = HERE / "many-dictionary-deltas.arrows"
    if regenerate:
        path.write_bytes(produced)
    pinned = path.read_bytes()
    assert pinned == produced
    carrier = pa.BufferReader(pinned)
    offsets = [0]
    events = []
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        offsets.append(carrier.tell())
    assert events == [
        "schema", (0, False), (1, False), (2, False), "record batch",
        (0, True), "record batch", (1, True), "record batch", "record batch",
        (0, True), "record batch",
    ]
    assert pinned[offsets[-1]:] == b"\xff" * 4 + b"\0" * 4

    def check_batch(batch, expected):
        dictionaries, indices, values = expected
        batch.validate(full=True)
        assert [col.dictionary.to_pylist() for col in batch.columns] == dictionaries
        assert [col.indices.to_pylist() for col in batch.columns] == indices
        assert [col.to_pylist() for col in batch.columns] == values

    # The second replay permutes only the three original base frames.
    permuted = pinned[:offsets[1]] + b"".join(pinned[offsets[i]:offsets[i + 1]] for i in (3, 1, 2))
    for label, source in (("original", pinned), ("mutated base order", permuted + pinned[offsets[4]:])):
        with ipc.open_stream(source) as reader:
            assert reader.schema == schema
            batches = list(reader)
        for batch, expected in zip(batches, cases, strict=True):
            check_batch(batch, expected)
        print(f"{path.name}: {label} preserves all snapshots under PyArrow {pa.__version__}")

    # Negative replay mutation. Port index 2 is in bounds only after its delta.
    corrupt = bytearray(pinned)
    assert struct.unpack_from("<i", corrupt, 1752) == (1,)
    struct.pack_into("<i", corrupt, 1752, 2)
    with ipc.open_stream(bytes(corrupt)) as reader:
        first = reader.read_next_batch()
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 2" in str(error), error
        else:
            raise AssertionError("PyArrow accepted a port index before its delta")
    check_batch(first, cases[0])
    print(f"{path.name}: mutated premature index rejected, earlier batch preserved")


def advertise_replacement_feature(produced, features=(1,)):
    # Insert a Schema table pointing at the producer's original field vector.
    # The original dictionary, record and EOS frames remain byte-identical.
    metadata_size, = struct.unpack_from("<I", produced, 4)
    assert struct.unpack_from("<I", produced, 32) == (12,)
    prefix = bytearray(produced[:36])
    growth = 32 + 8 * len(features)
    struct.pack_into("<I", prefix, 4, metadata_size + growth)
    struct.pack_into("<I", prefix, 32, 16)
    fragment = struct.pack(f"<6H4I{len(features)}QI", 12, 12, 0, 4, 0, 8, 12, growth, 4, len(features), *features, 0)
    advertised = bytes(prefix) + fragment + produced[36:]
    assert advertised[8 + metadata_size + growth:] == produced[8 + metadata_size:]
    return advertised


def check_many_dictionary_replacements(regenerate):
    dtype = pa.dictionary(pa.int32(), pa.string())
    schema = pa.schema([
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("port", dtype),
        pa.field("required", dtype, nullable=False),
    ])
    fruit, port, fixed = ["old", "gone", "retired"], ["雪", "Port"], ["fixed"]
    new, more_ports = ["new"], port + ["Oslo"]
    cases = [
        ([fruit, port, fixed], [[2, 0, None], [0, 1, None], [0, 0, 0]],
         [["retired", "old", None], ["雪", "Port", None], ["fixed"] * 3]),
        ([new, port, fixed], [[0, None], [1, 0], [0, 0]],
         [["new", None], ["Port", "雪"], ["fixed"] * 2]),
        ([new, more_ports, fixed], [[0, None, 0], [2, 1, None], [0, 0, 0]],
         [["new", None, "new"], ["Oslo", "Port", None], ["fixed"] * 3]),
        ([new + [None, "🧪"], more_ports, fixed], [[2, 1, 0], [2, 0, 1], [0, 0, 0]],
         [["🧪", None, "new"], ["Oslo", "雪", "Port"], ["fixed"] * 3]),
        ([[], more_ports, fixed], [[None, None], [1, 2], [0, 0]],
         [[None, None], ["Port", "Oslo"], ["fixed"] * 2]),
    ]
    output = pa.BufferOutputStream()
    with ipc.new_stream(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False, emit_dictionary_deltas=True,
    )) as writer:
        for dictionaries, indices, _ in cases:
            columns = [
                pa.DictionaryArray.from_arrays(
                    pa.array(column, type=pa.int32()), pa.array(dictionary, type=pa.string()),
                    ordered=field.type.ordered,
                )
                for column, dictionary, field in zip(indices, dictionaries, schema, strict=True)
            ]
            writer.write_batch(pa.record_batch(columns, schema=schema))
    produced = output.getvalue().to_pybytes()

    # PyArrow emits full replacements without advertising the feature.
    assert struct.unpack_from("<I", produced, 4) == (336,)
    advertised = advertise_replacement_feature(produced)

    def check_batch(batch, expected):
        dictionaries, indices, values = expected
        batch.validate(full=True)
        assert [col.dictionary.to_pylist() for col in batch.columns] == dictionaries
        assert [col.indices.to_pylist() for col in batch.columns] == indices
        assert [col.to_pylist() for col in batch.columns] == values

    for filename, source in (("many-dictionary-replacements.arrows", produced),
                             ("many-dictionary-replacements-advertised.arrows", advertised)):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        carrier = pa.BufferReader(source)
        events = []
        for message in ipc.MessageReader.open_stream(carrier):
            assert message.metadata_version == ipc.MetadataVersion.V5
            events.append(dictionary_header(message.metadata.to_pybytes())
                          if message.type == "dictionary" else message.type)
        assert events == [
            "schema", (0, False), (1, False), (2, False), "record batch",
            (0, False), "record batch", (1, True), "record batch",
            (0, True), "record batch", (0, False), "record batch",
        ]
        assert source[carrier.tell() - 8:] == b"\xff" * 4 + b"\0" * 4
        with ipc.open_stream(source) as reader:
            assert reader.schema == schema
            batches = list(reader)
        for batch, expected in zip(batches, cases, strict=True):
            check_batch(batch, expected)
        print(f"{filename}: reproduced and all snapshots read by PyArrow {pa.__version__}")

    # Retired-index mutation. Fruit index 2 was valid before the shrink to size 1.
    corrupt = bytearray(advertised)
    assert struct.unpack_from("<i", corrupt, 1744) == (0,)
    struct.pack_into("<i", corrupt, 1744, 2)
    with ipc.open_stream(bytes(corrupt)) as reader:
        first = reader.read_next_batch()
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 2" in str(error), error
        else:
            raise AssertionError("PyArrow accepted a retired fruit index")
    check_batch(first, cases[0])
    print("many-dictionary-replacements: mutated retired index rejected, earlier batch preserved")


def check_mixed_dictionary_stream(regenerate):
    schema = pa.schema([
        pa.field("count", pa.int32()),
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("required", pa.int32(), nullable=False),
        pa.field("port", pa.dictionary(pa.int32(), pa.string()), nullable=False),
    ])
    fruit, port = ["été", None, "🍐"], ["雪", "Paris"]
    supplied = [
        [[-2147483648, None, 2147483647, -1], [2, None, 1, 0], [0, -8, 12, -2], [1, 0, 1, 0]],
        [[], [], [], []],
        [[7, -10], [0, 2], [9, 0], [1, 1]],
    ]
    expected = [
        [supplied[0][0], ["🍐", None, None, "été"], supplied[0][2], ["Paris", "雪", "Paris", "雪"]],
        [[], [], [], []],
        [supplied[2][0], ["été", "🍐"], supplied[2][2], ["Paris", "Paris"]],
    ]
    output = pa.BufferOutputStream()
    with ipc.new_stream(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False,
    )) as writer:
        for count, fruit_indices, required, port_indices in supplied:
            columns = [
                pa.array(count, type=pa.int32()),
                pa.DictionaryArray.from_arrays(pa.array(fruit_indices, type=pa.int32()), pa.array(fruit), ordered=True),
                pa.array(required, type=pa.int32()),
                pa.DictionaryArray.from_arrays(pa.array(port_indices, type=pa.int32()), pa.array(port)),
            ]
            writer.write_batch(pa.record_batch(columns, schema=schema))
    produced = output.getvalue().to_pybytes()
    path = HERE / "mixed-dictionary-int32.arrows"
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    carrier = pa.BufferReader(source)
    offsets = [0]
    events = []
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        offsets.append(carrier.tell())
    assert events == ["schema", (0, False), (1, False), "record batch", "record batch", "record batch"]
    assert source[offsets[-1]:] == b"\xff" * 4 + b"\0" * 4

    # In-memory mutation only. Reverse the two complete base frames.
    _, schema_end, fruit_end, port_end, *_ = offsets
    permuted = source[:schema_end] + source[fruit_end:port_end] + source[schema_end:fruit_end] + source[port_end:]
    for label, bytes_ in (("producer", source), ("mutated base order", permuted)):
        with ipc.open_stream(bytes_) as reader:
            assert reader.schema == schema
            for batch, indices, values in zip(reader, supplied, expected, strict=True):
                batch.validate(full=True)
                assert batch.column(1).dictionary.to_pylist() == fruit
                assert batch.column(3).dictionary.to_pylist() == port
                assert batch.column(1).indices.to_pylist() == indices[1]
                assert batch.column(3).indices.to_pylist() == indices[3]
                assert [column.to_pylist() for column in batch.columns] == values
        print(f"{path.name}: {label} agrees with PyArrow {pa.__version__}")


def mixed_utf8_dictionary_case():
    schema = pa.schema([
        pa.field("label", pa.string()),
        pa.field("fruit", pa.dictionary(pa.int32(), pa.string(), ordered=True)),
        pa.field("count", pa.int32()),
        pa.field("note", pa.string(), nullable=False),
        pa.field("port", pa.dictionary(pa.int32(), pa.string()), nullable=False),
        pa.field("required", pa.int32(), nullable=False),
    ])
    dictionaries = {1: ["été", None, "🍐"], 4: ["雪", "Paris"]}
    supplied = [
        [["", None, "α", "🍐"], [2, None, 1, 0], [-1, None, 17, -2147483648],
         ["雪", "", "東京", "é"], [1, 0, 1, 0], [0, -8, 12, 2147483647]],
        [[], [], [], [], [], []],
        [[None, "été"], [0, 2], [7, -10], ["", "β"], [1, 0], [9, 0]],
    ]
    return schema, dictionaries, supplied


def write_mixed_dictionary_snapshots(open_writer, schema, batches, *, deltas=False, compression=None):
    output = pa.BufferOutputStream()
    with open_writer(output, schema, options=ipc.IpcWriteOptions(
        metadata_version=ipc.MetadataVersion.V5, use_legacy_format=False, emit_dictionary_deltas=deltas,
        compression=compression,
    )) as writer:
        for dictionaries, values in batches:
            columns = []
            for position, (field, cells) in enumerate(zip(schema, values, strict=True)):
                if position in dictionaries:
                    columns.append(pa.DictionaryArray.from_arrays(
                        pa.array(cells, type=field.type.index_type),
                        pa.array(dictionaries[position], type=field.type.value_type), ordered=field.type.ordered,
                    ))
                else:
                    columns.append(pa.array(cells, type=field.type))
            writer.write_batch(pa.record_batch(columns, schema=schema))
    return output.getvalue().to_pybytes()


def write_mixed_dictionary(open_writer, schema, dictionaries, supplied):
    return write_mixed_dictionary_snapshots(open_writer, schema, ((dictionaries, values) for values in supplied))


def check_mixed_dictionary_batch(batch, values, dictionaries):
    batch.validate(full=True)
    for position, (column, cells) in enumerate(zip(batch.columns, values, strict=True)):
        if position in dictionaries:
            base = dictionaries[position]
            assert column.dictionary.to_pylist() == base
            assert column.indices.to_pylist() == cells
            cells = [None if index is None else base[index] for index in cells]
        assert column.to_pylist() == cells


def check_mixed_utf8_dictionary_stream(regenerate):
    schema, dictionaries, supplied = mixed_utf8_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_stream, schema, dictionaries, supplied)
    path = HERE / "mixed-dictionary-utf8-int32.arrows"
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    carrier = pa.BufferReader(source)
    events = []
    end = 0
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        end = carrier.tell()
    assert events == ["schema", (0, False), (1, False), "record batch", "record batch", "record batch"]
    assert source[end:] == b"\xff" * 4 + b"\0" * 4
    with ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, values in zip(reader, supplied, strict=True):
            check_mixed_dictionary_batch(batch, values, dictionaries)
    print(f"{path.name}: reproduced and read by PyArrow {pa.__version__}")


def check_mixed_utf8_dictionary_file(regenerate):
    schema, dictionaries, supplied = mixed_utf8_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_file, schema, dictionaries, supplied)
    _, _, (bases, records) = file_block_vectors(produced)
    assert len(bases) == 2 and len(records) == 3
    for identifier, (offset, metadata, _) in enumerate(bases):
        assert dictionary_header(produced[offset + 8:offset + metadata]) == (identifier, False)

    # Relocate intact frames and permute both footer vectors. The first
    # physical record becomes the second record by footer ordinal.
    reordered = relocate_file(produced, [records[2], bases[0], records[0], records[1], bases[1]],
                              list(reversed(bases)), [records[0], records[2], records[1]])
    for filename, source, order, label in (
        ("file-mixed-dictionary-utf8-int32.arrow", produced, [0, 1, 2], "producer"),
        ("file-mixed-dictionary-utf8-int32-reordered.arrow", reordered, [0, 2, 1], "relocated mutation"),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        with ipc.open_file(path) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for ordinal in reversed(range(len(order))):
                check_mixed_dictionary_batch(reader.get_batch(ordinal), supplied[order[ordinal]], dictionaries)
            expected = [list(cells) for ordinal in order
                        for cells in zip(*supplied[ordinal], strict=True)]
            for row in expected:
                for position, base in dictionaries.items():
                    row[position] = None if row[position] is None else base[row[position]]
            assert [list(row) for row in zip(*(col.to_pylist() for col in reader.read_all().columns),
                                            strict=True)] == expected
        print(f"{filename}: {label} read in footer order by PyArrow {pa.__version__}")

    # Mutate the note field's first row end in footer record 1.
    corrupt = bytearray(reordered)
    assert struct.unpack_from("<i", corrupt, 972) == (0,)
    struct.pack_into("<i", corrupt, 972, 3)
    with ipc.open_file(bytes(corrupt)) as reader:
        check_mixed_dictionary_batch(reader.get_batch(0), supplied[0], dictionaries)
        try:
            reader.get_batch(1).validate(full=True)
        except pa.ArrowInvalid as error:
            assert "offset" in str(error).lower(), error
        else:
            raise AssertionError("PyArrow accepted a mutated plain Utf8 offset")
        check_mixed_dictionary_batch(reader.get_batch(2), supplied[1], dictionaries)
    print("file-mixed-dictionary-utf8-int32: bad-offset mutation rejected by PyArrow")


def mixed_signed_dictionary_case():
    index_types = {1: pa.int8(), 3: pa.int64(), 4: pa.int16(), 5: pa.int32()}
    schema = pa.schema([
        pa.field("label", pa.string()),
        pa.field("small", pa.dictionary(index_types[1], pa.string())),
        pa.field("count", pa.int32(), nullable=False),
        pa.field("wide", pa.dictionary(index_types[3], pa.string())),
        pa.field("middle", pa.dictionary(index_types[4], pa.string())),
        pa.field("regular", pa.dictionary(index_types[5], pa.string()), nullable=False),
    ])
    dictionaries = {
        1: ["first"] + [""] * 126 + ["edge"],
        3: ["東京", None, "雪"],
        4: [""] * 256 + ["256", "257"],
        5: ["normal", "é"],
    }
    supplied = [
        [["", None, "α", "🍐"], [127, None, 0, 127], [-1, 4, -2147483648, 2147483647],
         [2, 1, None, 0], [257, 256, None, 0], [1, 0, 0, 1]],
        [[], [], [], [], [], []],
        [["été", None], [0, 127], [7, -10], [0, None], [257, 256], [0, 1]],
    ]
    return schema, dictionaries, supplied


def check_mixed_signed_dictionary_stream(regenerate):
    schema, dictionaries, supplied = mixed_signed_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_stream, schema, dictionaries, supplied)
    path = HERE / "mixed-signed-dictionary-indices.arrows"
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    carrier = pa.BufferReader(source)
    messages = []
    spans = []
    start = 0
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        spans.append((start, 8 + message.metadata.size))
        messages.append(dictionary_header(message.metadata.to_pybytes())
                        if message.type == "dictionary" else message.type)
        start = carrier.tell()
    assert messages == [
        "schema", (0, False), (1, False), (2, False), (3, False), "record batch", "record batch", "record batch",
    ]
    assert source[start:] == b"\xff" * 4 + b"\0" * 4
    with ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, values in zip(reader, supplied, strict=True):
            check_mixed_dictionary_batch(batch, values, dictionaries)

    # Width-specific mutation of the last record's first Int64 index. The
    # value 2**32 would look like zero after a narrowing conversion.
    offset, metadata_length = spans[-1]
    record = target(source, table_slot(source, target(source, offset + 8), 2))
    buffers = target(source, table_slot(source, record, 2))
    wide_offset, wide_size = struct.unpack_from("<qq", source, buffers + 4 + 8 * 16)
    assert wide_size == 16
    corrupt = bytearray(source)
    assert struct.unpack_from("<q", corrupt, offset + metadata_length + wide_offset) == (0,)
    struct.pack_into("<q", corrupt, offset + metadata_length + wide_offset, 2**32)
    with ipc.open_stream(bytes(corrupt)) as reader:
        for values in supplied[:-1]:
            check_mixed_dictionary_batch(reader.read_next_batch(), values, dictionaries)
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "4294967296" in str(error), error
        else:
            raise AssertionError("PyArrow accepted the out-of-range Int64 index")
    print(f"{path.name}: all widths and Int64 out-of-range mutation checked with PyArrow {pa.__version__}")


def check_mixed_signed_dictionary_file(regenerate):
    schema, dictionaries, supplied = mixed_signed_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_file, schema, dictionaries, supplied)
    _, _, (bases, records) = file_block_vectors(produced)
    assert len(bases) == 4 and len(records) == 3
    assert [dictionary_header(produced[offset + 8:offset + metadata])
            for offset, metadata, _ in bases] == [(0, False), (1, False), (2, False), (3, False)]

    # Synthetic relocation of complete frames. Physical record 2 comes
    # first, and both footer vectors are independently permuted.
    physical = [records[2], bases[2], records[0], bases[0], records[1], bases[3], bases[1]]
    order = [0, 2, 1]
    reordered = relocate_file(produced, physical, [bases[i] for i in (2, 0, 3, 1)],
                              [records[i] for i in order])
    for filename, source, record_order, label in (
        ("file-mixed-signed-dictionary-indices.arrow", produced, range(3), "producer"),
        ("file-mixed-signed-dictionary-indices-reordered.arrow", reordered, order, "relocated mutation"),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        with ipc.open_file(path) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(record_order)
            for ordinal in reversed(range(len(record_order))):
                check_mixed_dictionary_batch(reader.get_batch(ordinal), supplied[record_order[ordinal]],
                                                  dictionaries)
            expected = []
            for position in range(len(schema)):
                cells = [cell for ordinal in record_order for cell in supplied[ordinal][position]]
                if position in dictionaries:
                    cells = [None if cell is None else dictionaries[position][cell] for cell in cells]
                expected.append(cells)
            assert [column.to_pylist() for column in reader.read_all().columns] == expected
        print(f"{filename}: {label} read in footer order by PyArrow {pa.__version__}")

    # Mutate the first live signed Int64 slot of footer record 1. The
    # eight-byte 2**32 word would decode as valid zero if narrowed to Int32.
    _, _, (_, reordered_records) = file_block_vectors(reordered)
    offset, metadata, _ = reordered_records[1]
    record = target(reordered, table_slot(reordered, target(reordered, offset + 8), 2))
    buffers = target(reordered, table_slot(reordered, record, 2))
    wide_offset, wide_size = struct.unpack_from("<qq", reordered, buffers + 4 + 8 * 16)
    assert wide_size == 16
    corrupt = bytearray(reordered)
    assert struct.unpack_from("<q", corrupt, offset + metadata + wide_offset) == (0,)
    struct.pack_into("<q", corrupt, offset + metadata + wide_offset, 2**32)
    with ipc.open_file(bytes(corrupt)) as reader:
        check_mixed_dictionary_batch(reader.get_batch(0), supplied[0], dictionaries)
        try:
            reader.get_batch(1).validate(full=True)
        except pa.ArrowInvalid as error:
            assert "4294967296" in str(error), error
        else:
            raise AssertionError("PyArrow accepted the out-of-range Int64 file index")
        check_mixed_dictionary_batch(reader.get_batch(2), supplied[1], dictionaries)
    print("file-mixed-signed-dictionary-indices: Int64 mutation rejected by PyArrow with full index")


def mixed_integer_dictionary_case():
    schema = pa.schema([
        pa.field("label", pa.string()),
        pa.field("small", pa.dictionary(pa.uint8(), pa.string())),
        pa.field("count", pa.int32(), nullable=False),
        pa.field("wide", pa.dictionary(pa.uint64(), pa.string())),
        pa.field("middle", pa.dictionary(pa.uint16(), pa.string())),
        pa.field("regular", pa.dictionary(pa.uint32(), pa.string()), nullable=False),
        pa.field("signed", pa.dictionary(pa.int8(), pa.string())),
    ])
    dictionaries = {
        1: ["first"] + [""] * 127 + ["high bit"],
        3: ["東京", None, "雪"],
        4: [""] * 256 + ["256", "257"],
        5: ["normal", "é"],
        6: ["signed zero", "signed one"],
    }
    supplied = [
        [["", None, "α", "🍐"], [128, None, 0, 128], [-1, 4, -2147483648, 2147483647],
         [2, 1, None, 0], [257, 256, None, 0], [1, 0, 0, 1], [1, None, 0, 0]],
        [[], [], [], [], [], [], []],
        [["été", None], [0, 128], [7, -10], [0, None], [257, 256], [0, 1], [None, 1]],
    ]
    return schema, dictionaries, supplied


def mutate_mixed_uint64_index(source, offset, metadata):
    record = target(source, table_slot(source, target(source, offset + 8), 2))
    buffers = target(source, table_slot(source, record, 2))
    wide_offset, wide_size = struct.unpack_from("<qq", source, buffers + 4 + 8 * 16)
    assert wide_size == 16
    corrupt = bytearray(source)
    assert struct.unpack_from("<Q", corrupt, offset + metadata + wide_offset) == (0,)
    struct.pack_into("<Q", corrupt, offset + metadata + wide_offset, 2**63 + 1)
    return bytes(corrupt)


def check_mixed_uint64_refusal(bad):
    assert bad.column(3).indices[0].as_py() == 2**63 + 1
    try:
        bad.validate(full=True)
    except pa.ArrowInvalid as error:
        # PyArrow exposes the unsigned value in the array, but its
        # validation diagnostic prints the bits as a signed integer.
        assert "out of bounds: -9223372036854775807" in str(error), error
    else:
        raise AssertionError("PyArrow accepted the out-of-range UInt64 index")


def check_mixed_integer_dictionary_stream(regenerate):
    schema, dictionaries, supplied = mixed_integer_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_stream, schema, dictionaries, supplied)
    path = HERE / "mixed-integer-dictionary-indices.arrows"
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    with ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, values in zip(reader, supplied, strict=True):
            check_mixed_dictionary_batch(batch, values, dictionaries)

    carrier = pa.BufferReader(source)
    events, frames = [], []
    start = 0
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        frames.append((start, 8 + message.metadata.size))
        start = carrier.tell()
    assert events == ["schema", (0, False), (1, False), (2, False), (3, False), (4, False)] + ["record batch"] * 3
    assert source[start:] == b"\xff" * 4 + b"\0" * 4

    # Synthetic mutation of the last record's live UInt64 slot. Its full
    # value is out of range, but its low 32 bits form an in-range index.
    corrupt = mutate_mixed_uint64_index(source, *frames[-1])
    with ipc.open_stream(corrupt) as reader:
        for values in supplied[:-1]:
            check_mixed_dictionary_batch(reader.read_next_batch(), values, dictionaries)
        check_mixed_uint64_refusal(reader.read_next_batch())
    print(f"{path.name}: genuine mixed signedness readback and synthetic UInt64 refusal by PyArrow {pa.__version__}")


def check_mixed_integer_dictionary_file(regenerate):
    schema, dictionaries, supplied = mixed_integer_dictionary_case()
    produced = write_mixed_dictionary(ipc.new_file, schema, dictionaries, supplied)
    _, _, (bases, records) = file_block_vectors(produced)
    assert len(bases) == 5 and len(records) == 3
    assert [dictionary_header(produced[offset + 8:offset + metadata])
            for offset, metadata, _ in bases] == [(identifier, False) for identifier in range(5)]

    # Synthetic relocation of complete frames. The frame at record-footer
    # ordinal 1 comes first physically, before any full dictionary base.
    physical = [records[2], bases[2], records[0], bases[0], records[1], bases[4], bases[1], bases[3]]
    record_order = [0, 2, 1]
    reordered = relocate_file(produced, physical, [bases[i] for i in (3, 1, 0, 4, 2)],
                              [records[i] for i in record_order])
    for filename, source, order, label in (
        ("file-mixed-integer-dictionary-indices.arrow", produced, range(3), "producer"),
        ("file-mixed-integer-dictionary-indices-reordered.arrow", reordered, record_order, "relocated mutation"),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        with ipc.open_file(path) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for ordinal in reversed(range(len(order))):
                check_mixed_dictionary_batch(reader.get_batch(ordinal), supplied[order[ordinal]], dictionaries)
            expected = []
            for position in range(len(schema)):
                cells = [cell for ordinal in order for cell in supplied[ordinal][position]]
                if position in dictionaries:
                    cells = [None if cell is None else dictionaries[position][cell] for cell in cells]
                expected.append(cells)
            assert [column.to_pylist() for column in reader.read_all().columns] == expected
        print(f"{filename}: {label} read in footer order by PyArrow {pa.__version__}")

    # Separate in-memory mutation of the selected live UInt64 slot.
    _, _, (_, reordered_records) = file_block_vectors(reordered)
    offset, metadata, _ = reordered_records[1]
    with ipc.open_file(mutate_mixed_uint64_index(reordered, offset, metadata)) as reader:
        check_mixed_dictionary_batch(reader.get_batch(0), supplied[0], dictionaries)
        check_mixed_uint64_refusal(reader.get_batch(1))
        check_mixed_dictionary_batch(reader.get_batch(2), supplied[1], dictionaries)
    print("file-mixed-integer-dictionary-indices: synthetic UInt64 refusal preserves earlier indexed read")


def mixed_dictionary_values_case():
    schema = pa.schema([
        pa.field("label", pa.string()),
        pa.field("amount", pa.dictionary(pa.uint8(), pa.int32())),
        pa.field("count", pa.int32()),
        pa.field("name", pa.dictionary(pa.int16(), pa.string()), nullable=False),
    ])
    dictionaries = {1: [-2147483648, None, 2147483647, -7], 3: ["é", None, ""]}
    supplied = [
        [["α", "", None, "雪", "z"], [0, 1, None, 2, 3], [-1, None, 0, 1, 2], [1, 0, 2, 0, 1]],
        [[None, "β"], [3, 0], [-2, 7], [2, 0]],
    ]
    return schema, dictionaries, supplied


def check_mixed_dictionary_values(regenerate):
    schema, dictionaries, supplied = mixed_dictionary_values_case()
    path = HERE / "mixed-dictionary-values.arrows"
    produced = write_mixed_dictionary(ipc.new_stream, schema, dictionaries, supplied)
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    with ipc.open_stream(source) as reader:
        assert reader.schema == schema
        for batch, values in zip(reader, supplied, strict=True):
            check_mixed_dictionary_batch(batch, values, dictionaries)
    with ipc.open_stream(source) as reader:
        first = reader.read_next_batch()
        assert first.column(1).null_count == 1
        assert first.column(1).indices.is_null().to_pylist() == [False, False, True, False, False]
        assert first.column(1).is_null().to_pylist() == [False, True, True, False, False]
        assert first.column(3).null_count == 0
        assert first.column(3).is_null().to_pylist() == [True, False, False, False, True]

    carrier = pa.BufferReader(source)
    events, frames = [], []
    start = 0
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        frames.append((start, 8 + message.metadata.size))
        start = carrier.tell()
    assert events == ["schema", (0, False), (1, False), "record batch", "record batch"]
    assert source[start:] == b"\xff" * 4 + b"\0" * 4

    # Mutation: give the UTF-8 base only the two descriptors of a fixed-width layout.
    text_base = frames[2][0]
    dictionary = target(source, table_slot(source, target(source, text_base + 8), 2))
    batch = target(source, table_slot(source, dictionary, 1))
    descriptors = target(source, table_slot(source, batch, 2))
    assert struct.unpack_from("<I", source, descriptors) == (3,)
    wrong_layout = source[:descriptors] + struct.pack("<I", 2) + source[descriptors + 4:]
    try:
        with ipc.open_stream(wrong_layout) as reader:
            reader.read_next_batch()
    except OSError as error:
        assert "buffer_index out of range" in str(error), error
    else:
        raise AssertionError("PyArrow accepted a UTF-8 base with a fixed-width descriptor count")

    # Mutation: a live index outside the numeric dictionary in the second record.
    offset, metadata = frames[-1]
    record = target(source, table_slot(source, target(source, offset + 8), 2))
    buffers = target(source, table_slot(source, record, 2))
    relative, length = struct.unpack_from("<qq", source, buffers + 4 + 4 * 16)
    assert length == 2
    slot = offset + metadata + relative
    assert source[slot] == 3
    bad_index = source[:slot] + bytes([4]) + source[slot + 1:]
    with ipc.open_stream(bad_index) as reader:
        check_mixed_dictionary_batch(reader.read_next_batch(), supplied[0], dictionaries)
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 4" in str(error), error
        else:
            raise AssertionError("PyArrow accepted an out-of-range numeric dictionary index")
    print(f"{path.name}: Int32 endpoints, both null routes, and synthetic layout/index refusals by PyArrow {pa.__version__}")


def check_mixed_dictionary_value_file(regenerate):
    schema, dictionaries, supplied = mixed_dictionary_values_case()
    supplied.append([["δ"], [2], [9], [1]])
    produced = write_mixed_dictionary(ipc.new_file, schema, dictionaries, supplied)
    _, _, (bases, records) = file_block_vectors(produced)
    assert len(bases) == 2 and len(records) == 3
    assert [dictionary_header(produced[offset + 8:offset + metadata])
            for offset, metadata, _ in bases] == [(0, False), (1, False)]

    # Relocate complete frames and update descriptor offsets. The second
    # record-footer ordinal comes physically before both dictionary bodies.
    reordered = relocate_file(produced, [records[2], bases[0], records[0], bases[1], records[1]],
                              bases[::-1], [records[i] for i in (0, 2, 1)])
    for filename, source, order, label in (
        ("file-mixed-dictionary-values.arrow", produced, (0, 1, 2), "producer"),
        ("file-mixed-dictionary-values-reordered.arrow", reordered, (0, 2, 1), "relocated mutation"),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        with ipc.open_file(source) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for ordinal in reversed(range(len(order))):
                check_mixed_dictionary_batch(reader.get_batch(ordinal), supplied[order[ordinal]], dictionaries)
            first = reader.get_batch(0)
            numeric, text = first[1], first[3]
            assert numeric.dictionary.to_pylist() == [-2147483648, None, 2147483647, -7]
            assert numeric.indices.to_pylist() == [0, 1, None, 2, 3]
            assert numeric.null_count == 1
            assert numeric.to_pylist() == [-2147483648, None, None, 2147483647, -7]
            assert not reader.schema[3].nullable and text.null_count == 0
            assert text.indices[0].as_py() == 1 and text[0].as_py() is None
            columns = []
            for position in range(len(schema)):
                cells = [cell for ordinal in order for cell in supplied[ordinal][position]]
                if position in dictionaries:
                    cells = [None if cell is None else dictionaries[position][cell] for cell in cells]
                columns.append(cells)
            assert [column.to_pylist() for column in reader.read_all().columns] == columns
        print(f"{filename}: {label} read in footer order by PyArrow {pa.__version__}")

    # Synthetic UInt8 slot mutation in the physically first record, which
    # is second in footer order. The earlier and later reads still succeed.
    _, _, (_, selected) = file_block_vectors(reordered)
    offset, metadata, _ = selected[1]
    record = target(reordered, table_slot(reordered, target(reordered, offset + 8), 2))
    buffers = target(reordered, table_slot(reordered, record, 2))
    relative, length = struct.unpack_from("<qq", reordered, buffers + 4 + 4 * 16)
    assert length == 1
    slot = offset + metadata + relative
    assert reordered[slot] == 2
    bad = reordered[:slot] + bytes([4]) + reordered[slot + 1:]
    with ipc.open_file(bad) as reader:
        check_mixed_dictionary_batch(reader.get_batch(0), supplied[0], dictionaries)
        try:
            reader.get_batch(1).validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 4" in str(error), error
        else:
            raise AssertionError("PyArrow accepted an out-of-range Int32 dictionary index")
        check_mixed_dictionary_batch(reader.get_batch(2), supplied[1], dictionaries)
    print("file-mixed-dictionary-values: synthetic index refusal preserves independent indexed reads")


def check_mixed_dictionary_value_deltas(regenerate):
    schema, _, _ = mixed_dictionary_values_case()
    base = {1: [-2147483648, None], 3: ["é", None]}
    numeric = {1: base[1] + [2147483647, None, -7], 3: base[3]}
    final = {1: numeric[1], 3: numeric[3] + ["", "雪"]}
    snapshots = [base, numeric, final]
    supplied = [
        [["α", "", None], [0, 1, None], [-1, None, 1], [1, 0, 1]],
        [[None, "β"], [2, 3], [-2, 7], [0, 1]],
        [["δ", None, ""], [4, None, 2], [9, 0, -1], [3, 2, 1]],
    ]
    path = HERE / "mixed-dictionary-value-deltas.arrows"
    produced = write_mixed_dictionary_snapshots(ipc.new_stream, schema, zip(snapshots, supplied, strict=True), deltas=True)
    if regenerate:
        path.write_bytes(produced)
    source = path.read_bytes()
    assert source == produced
    with ipc.open_stream(source) as reader:
        assert reader.schema == schema
        batches = list(reader)
    # Inspect each earlier batch after all appends have been consumed.
    for batch, values, dictionaries in zip(batches, supplied, snapshots, strict=True):
        check_mixed_dictionary_batch(batch, values, dictionaries)
    assert batches[0][1].indices.to_pylist() == [0, 1, None]
    assert batches[0][1].to_pylist() == [-2147483648, None, None]
    assert batches[0][1].null_count == 1
    assert batches[1][1].indices.to_pylist() == [2, 3] and batches[1][1].to_pylist() == [2147483647, None]
    assert not schema[3].nullable and batches[0][3].null_count == 0 and batches[0][3][0].as_py() is None

    carrier = pa.BufferReader(source)
    events, frames = [], []
    start = 0
    for message in ipc.MessageReader.open_stream(carrier):
        assert message.metadata_version == ipc.MetadataVersion.V5
        events.append(dictionary_header(message.metadata.to_pybytes())
                      if message.type == "dictionary" else message.type)
        frames.append((start, 8 + message.metadata.size, carrier.tell()))
        start = carrier.tell()
    assert events == ["schema", (0, False), (1, False), "record batch",
                      (0, True), "record batch", (1, True), "record batch"]
    assert source[start:] == b"\xff" * 4 + b"\0" * 4

    # Synthetic mutation: an index in the second record requires a UTF-8 cell
    # that only the following delta supplies.
    offset, metadata, _ = frames[5]
    record = target(source, table_slot(source, target(source, offset + 8), 2))
    buffers = target(source, table_slot(source, record, 2))
    relative, length = struct.unpack_from("<qq", source, buffers + 4 + 8 * 16)
    assert length == 4
    slot = offset + metadata + relative
    assert struct.unpack_from("<h", source, slot) == (0,)
    bad = source[:slot] + struct.pack("<h", 2) + source[slot + 2:]
    with ipc.open_stream(bad) as reader:
        first = reader.read_next_batch()
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 2" in str(error), error
        else:
            raise AssertionError("PyArrow accepted a future dictionary index")
        check_mixed_dictionary_batch(first, supplied[0], snapshots[0])
    print(f"{path.name}: genuine per-ID typed deltas, original batch snapshots and synthetic future-index refusal by PyArrow {pa.__version__}")


def check_mixed_dictionary_value_delta_file(regenerate):
    schema, _, _ = mixed_dictionary_values_case()
    base = {1: [-2147483648, None], 3: ["é", None]}
    numeric = {1: base[1] + [2147483647, None], 3: base[3]}
    both = {1: numeric[1], 3: base[3] + ["", "雪"]}
    final = {1: both[1] + [-7], 3: both[3]}
    supplied = [
        [["α", "", None], [0, 1, None], [-1, None, 1], [1, 0, 1]],
        [[None, "β"], [2, 3], [-2, 7], [0, 1]],
        [["δ", ""], [1, 2], [9, 0], [3, 2]],
        [["雪", None], [4, 2], [-1, None], [1, 3]],
    ]
    produced = write_mixed_dictionary_snapshots(
        ipc.new_file, schema, zip([base, numeric, both, final], supplied, strict=True), deltas=True,
    )
    _, _, (dictionaries, records) = file_block_vectors(produced)
    assert len(dictionaries) == 5 and len(records) == 4
    # Synthetic relocation of intact frames. The first physical record uses
    # appended indices and precedes all dictionaries. Reverse the two Int32
    # deltas in the footer so observing the result distinguishes footer order.
    physical = [records[3], dictionaries[4], records[0], dictionaries[1],
                dictionaries[2], records[2], dictionaries[0], dictionaries[3], records[1]]
    dictionary_order = [1, 0, 4, 3, 2]
    record_order = [0, 3, 1, 2]
    relocated = relocate_file(produced, physical, [dictionaries[i] for i in dictionary_order],
                              [records[i] for i in record_order])
    alternate = {1: base[1] + [-7, 2147483647, None], 3: final[3]}
    headers = [(0, False), (1, False), (0, True), (1, True), (0, True)]
    for filename, source, order, cells, update_headers, label in (
        ("file-mixed-dictionary-value-deltas.arrow", produced, range(4), final, headers, "producer"),
        ("file-mixed-dictionary-value-deltas-reordered.arrow", relocated, record_order, alternate,
         [headers[i] for i in dictionary_order], "relocated mutation"),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source, filename
        _, _, (updates, _) = file_block_vectors(source)
        assert [dictionary_header(source[offset + 8:offset + metadata])
                for offset, metadata, _ in updates] == update_headers
        with ipc.open_file(source) as reader:
            assert reader.schema == schema and reader.num_record_batches == len(order)
            for ordinal in reversed(range(len(order))):
                check_mixed_dictionary_batch(reader.get_batch(ordinal), supplied[order[ordinal]], cells)
            first = reader.get_batch(0)
            assert first[1].indices.to_pylist() == [0, 1, None]
            assert first[1].to_pylist() == [-2147483648, None, None] and first[1].null_count == 1
            assert not reader.schema[3].nullable and first[3].null_count == 0
            assert first[3].indices[0].as_py() == 1 and first[3][0].as_py() is None
            expected = []
            for position in range(len(schema)):
                column = [cell for ordinal in order for cell in supplied[ordinal][position]]
                if position in cells:
                    column = [None if index is None else cells[position][index] for index in column]
                expected.append(column)
            assert [column.to_pylist() for column in reader.read_all().columns] == expected
        print(f"{filename}: {label} with typed final footer dictionaries read by PyArrow {pa.__version__}")


def check_mixed_dictionary_value_replacements(regenerate):
    schema, _, _ = mixed_dictionary_values_case()
    numeric_base, text_base = [-2147483648, None, 7], ["é", None, "old"]
    numeric_new, text_new = [2147483647, None], ["雪", None]
    snapshots = [
        {1: numeric_base, 3: text_base}, {1: numeric_new, 3: text_base}, {1: numeric_new, 3: text_new},
        {1: numeric_new + [-7], 3: text_new}, {1: [], 3: text_new},
    ]
    supplied = [
        [["α", "", None, "old"], [2, 1, None, 0], [-1, None, 0, 1], [1, 2, 0, 1]],
        [[None, "β"], [0, 1], [-2, 7], [2, 1]],
        [["δ", ""], [1, 0], [9, 0], [0, 1]],
        [["next", None], [2, 1], [5, None], [1, 0]],
        [[None], [None], [0], [0]],
    ]
    produced = write_mixed_dictionary_snapshots(
        ipc.new_stream, schema, zip(snapshots, supplied, strict=True), deltas=True,
    )
    advertised = advertise_replacement_feature(produced)

    for filename, source, feature in (
        ("mixed-dictionary-value-replacements.arrows", produced, []),
        ("mixed-dictionary-value-replacements-advertised.arrows", advertised, [1]),
    ):
        path = HERE / filename
        if regenerate:
            path.write_bytes(source)
        assert path.read_bytes() == source
        carrier = pa.BufferReader(source)
        frames, headers = [], []
        offset = 0
        for message in ipc.MessageReader.open_stream(carrier):
            assert message.metadata_version == ipc.MetadataVersion.V5
            metadata = message.metadata.to_pybytes()
            if message.type == "schema":
                payload = target(metadata, table_slot(metadata, target(metadata, 0), 2))
                vector = table_slot(metadata, payload, 3)
                features = []
                if vector is not None:
                    start = target(metadata, vector)
                    count, = struct.unpack_from("<I", metadata, start)
                    features = list(struct.unpack_from(f"<{count}q", metadata, start + 4))
                assert features == feature
            headers.append(dictionary_header(metadata) if message.type == "dictionary" else message.type)
            frames.append((offset, 8 + message.metadata.size))
            offset = carrier.tell()
        assert headers == ["schema", (0, False), (1, False), "record batch", (0, False), "record batch",
                           (1, False), "record batch", (0, True), "record batch", (0, False), "record batch"]
        assert source[offset:] == b"\xff" * 4 + b"\0" * 4
        with ipc.open_stream(source) as reader:
            assert reader.schema == schema
            batches = list(reader)
        for batch, values, dictionaries in zip(batches, supplied, snapshots, strict=True):
            check_mixed_dictionary_batch(batch, values, dictionaries)
        assert batches[0][1].indices.to_pylist() == [2, 1, None, 0]
        assert batches[0][1].to_pylist() == [7, None, None, -2147483648]
        assert batches[0][1].null_count == 1 and batches[0][3].null_count == 0
        assert batches[0][3].indices[0].as_py() == 1 and batches[0][3][0].as_py() is None
        label = "Schema feature mutation" if feature else "unmodified producer"
        print(f"{filename}: {label} and all typed generation snapshots replayed by PyArrow {pa.__version__}")

    # Synthetic stale index in the first record after the Int32 shrink.
    offset, metadata = frames[5]
    record = target(advertised, table_slot(advertised, target(advertised, offset + 8), 2))
    buffers = target(advertised, table_slot(advertised, record, 2))
    relative, size = struct.unpack_from("<qq", advertised, buffers + 4 + 4 * 16)
    assert size == 2
    slot = offset + metadata + relative
    assert advertised[slot] == 0
    stale = advertised[:slot] + bytes([2]) + advertised[slot + 1:]
    with ipc.open_stream(stale) as reader:
        first = reader.read_next_batch()
        try:
            reader.read_next_batch().validate(full=True)
        except pa.ArrowInvalid as error:
            assert "out of bounds: 2" in str(error), error
        else:
            raise AssertionError("PyArrow accepted a retired numeric index")
    check_mixed_dictionary_batch(first, supplied[0], snapshots[0])
    print("mixed typed replacements: synthetic retired index refused; earlier PyArrow batch preserved")


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="write producer bytes")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_version == "26.0.1"
    for name, (produced, expected) in fixtures().items():
        path = HERE / name
        if args.regenerate:
            path.write_bytes(produced)
        pinned = path.read_bytes()
        assert pinned == produced, f"PyArrow reproduction differs for {name}"
        reader = ipc.open_stream(pinned)
        batches = list(reader)
        actual = [reader.schema.names, [batch.column(0).to_pylist() for batch in batches]]
        assert actual == expected, (name, actual, expected)
        print(f"{name}: reproduced and read by PyArrow {pa.__version__}")
    check_file_replacement((HERE / "replacement.arrows").read_bytes())
    print("PyArrow IPC file writer refused dictionary replacement")
    check_two_dictionaries(args.regenerate)
    check_many_dictionaries(args.regenerate)
    check_many_dictionary_file(args.regenerate)
    check_many_dictionary_delta_file(args.regenerate)
    check_many_dictionary_deltas(args.regenerate)
    check_many_dictionary_replacements(args.regenerate)
    check_mixed_dictionary_stream(args.regenerate)
    check_mixed_utf8_dictionary_stream(args.regenerate)
    check_mixed_utf8_dictionary_file(args.regenerate)
    check_mixed_signed_dictionary_stream(args.regenerate)
    check_mixed_signed_dictionary_file(args.regenerate)
    check_mixed_integer_dictionary_stream(args.regenerate)
    check_mixed_integer_dictionary_file(args.regenerate)
    check_mixed_dictionary_values(args.regenerate)
    check_mixed_dictionary_value_file(args.regenerate)
    check_mixed_dictionary_value_deltas(args.regenerate)
    check_mixed_dictionary_value_replacements(args.regenerate)
    check_mixed_dictionary_value_delta_file(args.regenerate)


if __name__ == "__main__":
    main()
