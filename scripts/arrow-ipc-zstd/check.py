#!/usr/bin/env python3
"""Compare standalone Lean reads with PyArrow and hand-assembled IPC buffers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

import flatbuffers
import pyarrow as pa

ROOT = Path(__file__).resolve().parents[2]
DRIVER = Path("tools/arrow-ipc-zstd/ArrowIpcZstdRead.lean")
LAKE = os.environ.get("LAKE", "lake")
CAP = 64 * 1024 * 1024
EOS = struct.pack("<II", 0xFFFFFFFF, 0)
SCHEMA = pa.schema([
    pa.field("id", pa.int32(), nullable=False),
    pa.field("text", pa.string()),
    pa.field("tail", pa.int32(), nullable=False),
])


def unpack(fmt, data, at):
    return struct.unpack_from("<" + fmt, data, at)[0]


def slot(data, table, index):
    vtable = table - unpack("i", data, table)
    entry = 4 + 2 * index
    offset = unpack("H", data, vtable + entry) if entry < unpack("H", data, vtable) else 0
    return table + offset if offset else None


def follow(data, at):
    return at + unpack("I", data, at)


def scalar(data, table, index, fmt):
    at = slot(data, table, index)
    return unpack(fmt, data, at) if at is not None else 0


def vector_pairs(data, table, index):
    at = slot(data, table, index)
    if at is None:
        return []
    vector = follow(data, at)
    return [list(struct.unpack_from("<qq", data, vector + 4 + 16 * i))
            for i in range(unpack("I", data, vector))]


def messages(stream):
    offset = 0
    while True:
        marker, size = struct.unpack_from("<II", stream, offset)
        assert marker == 0xFFFFFFFF
        offset += 8
        if size == 0:
            assert offset == len(stream)
            return
        metadata = stream[offset:offset + size]
        root = follow(metadata, 0)
        kind = scalar(metadata, root, 1, "B")
        length = scalar(metadata, root, 3, "q")
        start = offset + size
        yield kind, metadata, stream[start:start + length]
        offset = start + length


def write_stream(batches, compression):
    sink = pa.BufferOutputStream()
    options = pa.ipc.IpcWriteOptions(metadata_version=pa.ipc.MetadataVersion.V5,
                                     compression=compression, use_threads=False)
    with pa.ipc.new_stream(sink, SCHEMA, options=options) as writer:
        for batch in batches:
            writer.write_batch(batch)
    return sink.getvalue().to_pybytes()


def record_view(metadata):
    table = follow(metadata, slot(metadata, follow(metadata, 0), 2))
    return (scalar(metadata, table, 0, "q"), vector_pairs(metadata, table, 1),
            vector_pairs(metadata, table, 2), table)


def expected(batch, nodes, body, descriptors, encodings, expanded):
    return {
        "fields": [[f.name, f.nullable, {"int32": "int32", "string": "utf8"}[str(f.type)]]
                   for f in batch.schema],
        "rows": batch.num_rows,
        "bodyLength": len(body),
        "nodes": [list(node) for node in nodes],
        "buffers": [[*descriptor, encoding, list(octets)]
                    for descriptor, encoding, octets in zip(descriptors, encodings, expanded, strict=True)],
        "columns": [column.to_pylist() for column in batch.columns],
    }


def genuine(add, directory):
    samples = ["", "é", "雪とé", "arrow/column-buffer/", "δ: validity, offsets, and bytes"] * 9
    batches = [
        pa.RecordBatch.from_arrays([
            pa.array([-17 if i % 7 else 2147483647 for i in range(200)]),
            pa.array([None if i % 17 == 0 else samples[i % len(samples)] * (i % 11)
                      for i in range(200)]),
            pa.array([-2147483648 if i % 3 else 9 for i in range(200)]),
        ], schema=SCHEMA),
        pa.RecordBatch.from_arrays([pa.array([], type=f.type) for f in SCHEMA], schema=SCHEMA),
    ]
    compressed = write_stream(batches, "zstd")
    plain = write_stream(batches, None)
    (directory / "pyarrow-zstd.arrows").write_bytes(compressed)
    (directory / "pyarrow-plain.arrows").write_bytes(plain)
    with pa.ipc.open_stream(compressed) as reader:
        reference = list(reader)
    assert reference == batches
    compressed_frames = list(messages(compressed))
    plain_frames = list(messages(plain))
    assert [frame[0] for frame in compressed_frames] == [1, 3, 3]
    assert [frame[0] for frame in plain_frames] == [1, 3, 3]
    actual_compression = 0
    for index, (batch, (_, metadata, body), (_, plain_metadata, plain_body)) in enumerate(
        zip(reference, compressed_frames[1:], plain_frames[1:], strict=True)
    ):
        rows, nodes, descriptors, record = record_view(metadata)
        p_rows, p_nodes, p_descriptors, _ = record_view(plain_metadata)
        assert rows == p_rows == batch.num_rows and nodes == p_nodes
        compression = follow(metadata, slot(metadata, record, 3))
        assert scalar(metadata, compression, 0, "b") == 1
        assert scalar(metadata, compression, 1, "b") == 0
        encodings, expanded = [], []
        for (offset, length), (p_offset, p_length) in zip(descriptors, p_descriptors, strict=True):
            data = plain_body[p_offset:p_offset + p_length]
            expanded.append(data)
            if length == 0:
                assert data == b""
                encodings.append(["empty"])
                continue
            declared = unpack("q", body, offset)
            if declared == -1:
                assert body[offset + 8:offset + length] == data
                encodings.append(["literal"])
            else:
                assert declared == len(data)
                assert body[offset + 8:offset + 12] == bytes.fromhex("28b52ffd")
                encodings.append(["zstd", declared])
                actual_compression += length - 8 < declared
        add(f"pyarrow-{index}", compressed_frames[0][1], metadata, body,
            expected(batch, nodes, body, descriptors, encodings, expanded))
    assert actual_compression >= 2, "genuine reference must include multiple compressed payloads"
    _, metadata, body = plain_frames[1]
    add("uncompressed", plain_frames[0][1], metadata, body, "metadata (missingCompression)",
        legacy=["ok", "ok", "ok"])
    return actual_compression


def finish_message(builder, tag, payload, body_length=0):
    builder.StartObject(5)
    builder.PrependInt16Slot(0, 4, 0)  # MetadataVersion.V5
    builder.PrependUint8Slot(1, tag, 0)
    builder.PrependUOffsetTRelativeSlot(2, payload, 0)
    builder.PrependInt64Slot(3, body_length, 0)
    builder.Finish(builder.EndObject())
    metadata = bytes(builder.Output())
    return metadata + b"\0" * (-len(metadata) % 8)


def schema_metadata(features=(), endian=0, shared_name=None):
    builder = flatbuffers.Builder(256)
    shared_offset = builder.CreateString(shared_name) if shared_name is not None else None
    fields = []
    for field in SCHEMA:
        name = shared_offset if shared_offset is not None else builder.CreateString(field.name)
        if field.type == pa.int32():
            builder.StartObject(2)
            builder.PrependInt32Slot(0, 32, 0)
            builder.PrependBoolSlot(1, True, False)
            tag = 2
        else:
            builder.StartObject(0)
            tag = 5
        payload = builder.EndObject()
        builder.StartObject(7)
        builder.PrependUOffsetTRelativeSlot(0, name, 0)
        builder.PrependBoolSlot(1, field.nullable, False)
        builder.PrependUint8Slot(2, tag, 0)
        builder.PrependUOffsetTRelativeSlot(3, payload, 0)
        fields.append(builder.EndObject())
    builder.StartVector(4, len(fields), 4)
    for field in reversed(fields):
        builder.PrependUOffsetTRelative(field)
    field_vector = builder.EndVector()
    builder.StartVector(8, len(features), 8)
    for feature in reversed(features):
        builder.PrependInt64(feature)
    feature_vector = builder.EndVector()
    builder.StartObject(4)
    builder.PrependInt16Slot(0, endian, 0)
    builder.PrependUOffsetTRelativeSlot(1, field_vector, 0)
    builder.PrependUOffsetTRelativeSlot(3, feature_vector, 0)
    return finish_message(builder, 1, builder.EndObject())


def pair_vector(builder, pairs):
    # FieldNode and Buffer both store two adjacent signed 64-bit words.
    builder.StartVector(16, len(pairs), 8)
    for first, second in reversed(pairs):
        builder.PrependInt64(second)
        builder.PrependInt64(first)
    return builder.EndVector()


def record_metadata(nodes, descriptors, body_length, codec=1, method=0, counts=(), rows=2):
    builder = flatbuffers.Builder(256)
    node_vector = pair_vector(builder, nodes)
    buffer_vector = pair_vector(builder, descriptors)
    compression = None
    if codec is not None:
        builder.StartObject(2)
        builder.PrependInt8Slot(0, codec, 0)
        builder.PrependInt8Slot(1, method, 0)
        compression = builder.EndObject()
    count_vector = None
    if counts:
        builder.StartVector(8, len(counts), 8)
        for count in reversed(counts):
            builder.PrependInt64(count)
        count_vector = builder.EndVector()
    builder.StartObject(5)
    builder.PrependInt64Slot(0, rows, 0)
    builder.PrependUOffsetTRelativeSlot(1, node_vector, 0)
    builder.PrependUOffsetTRelativeSlot(2, buffer_vector, 0)
    if compression is not None:
        builder.PrependUOffsetTRelativeSlot(3, compression, 0)
    if count_vector is not None:
        builder.PrependUOffsetTRelativeSlot(4, count_vector, 0)
    return finish_message(builder, 3, builder.EndObject(), body_length)


def zstd_block(kind, size, body=b"", *, last=False):
    return (8 * size + 2 * kind + int(last)).to_bytes(3, "little") + body


def raw_frame(data):
    # RFC 8878 single-segment frame, one last raw block, no checksum.
    assert len(data) < 256
    return bytes.fromhex("28b52ffd20") + bytes([len(data)]) + zstd_block(0, len(data), data, last=True)


def length_word(length, data=b""):
    return struct.pack("<q", length) + data


def place(pieces):
    descriptors, body = [], bytearray()
    for data in pieces:
        descriptors.append((len(body), len(data)))
        body.extend(data)
        body.extend(b"\xa5" * (-len(body) % 8))
    return descriptors, bytes(body)


def framed(metadata, body=b""):
    return struct.pack("<II", 0xFFFFFFFF, len(metadata)) + metadata + body


def independent(add, directory):
    schema = schema_metadata()
    nodes = [(2, 0), (2, 1), (2, 0)]
    int_data = struct.pack("<ii", -2147483648, 2147483647)
    offsets = struct.pack("<iii", 0, 2, 2)
    tail = struct.pack("<ii", 9, -7)
    expanded = [b"", int_data, b"\x01", offsets, "é".encode(), b"", tail]
    pieces = [b"", length_word(8, raw_frame(int_data)), length_word(-1, b"\x01"),
              length_word(-1, offsets), length_word(-1, "é".encode()),
              length_word(0, raw_frame(b"")), length_word(8, raw_frame(tail))]
    encodings = [["empty"], ["zstd", 8], ["literal"], ["literal"], ["literal"],
                 ["zstd", 0], ["zstd", 8]]
    descriptors, body = place(pieces)
    metadata = record_metadata(nodes, descriptors, len(body))
    carrier = framed(schema) + framed(metadata, body) + EOS
    (directory / "independent.arrows").write_bytes(carrier)
    with pa.ipc.open_stream(carrier) as reader:
        batch, = reader
    assert [column.to_pylist() for column in batch.columns] == [
        [-2147483648, 2147483647], ["é", None], [9, -7]
    ]
    observation = expected(batch, nodes, body, descriptors, encodings, expanded)
    total = sum(map(len, expanded))
    add("independent", schema, metadata, body, observation, cap=total, work_cap=0)
    shared_schema = schema_metadata(shared_name="name")
    with pa.ipc.open_stream(framed(shared_schema) + framed(metadata, body) + EOS) as reader:
        shared_batch, = reader
    shared_observation = expected(shared_batch, nodes, body, descriptors, encodings, expanded)
    add("shared-name-at-cap", shared_schema, metadata, body, shared_observation, name_cap=12)
    add("shared-name-below-cap", shared_schema, metadata, body, "schemaNameBytesLimit 12 11", name_cap=11)
    add("compressed-feature", schema_metadata((2,)), metadata, body, observation,
        legacy=["unsupported (schemaFeatures)", "unsupported (compression)",
                "metadata (unsupported (schemaFeatures))"])
    add("other-schema-feature", schema_metadata((2, 1)), metadata, body,
        "schema (unsupported (schemaFeatures))")
    add("big-endian", schema_metadata(endian=1), metadata, body, "schema (unsupported (endianness 1))")

    def rejected(name, error, *, changed_pieces=pieces, changed_nodes=nodes,
                 change_layout=lambda ranges: ranges, change_body=lambda body: body,
                 cap=CAP, work_cap=None, **options):
        ranges, source = place(changed_pieces)
        wire = record_metadata(changed_nodes, change_layout(ranges), len(source), **options)
        add(name, schema, wire, change_body(source), error, cap=cap, work_cap=work_cap)

    def replace(index, replacement):
        return [replacement if i == index else piece for i, piece in enumerate(pieces)]

    # The empty raw and compressed blocks charge 2*8 and 5*8 respectively.
    int_frame = (bytes.fromhex("28b52ffd2008") + zstd_block(0, 8, int_data)
                 + zstd_block(0, 0) + zstd_block(2, 2, b"\0\0", last=True))
    # An 8 MiB advertised window retains only 7 bytes before the last two blocks.
    tail_frame = (bytes.fromhex("28b52ffd0068") + zstd_block(0, 7, tail[:7])
                  + zstd_block(0, 0) + zstd_block(1, 1, tail[7:], last=True))
    history_pieces = replace(1, length_word(8, int_frame))
    history_pieces[-1] = length_word(8, tail_frame)
    ranges, source = place(history_pieces)
    wire = record_metadata(nodes, ranges, len(source))
    carrier = framed(schema) + framed(wire, source) + EOS
    (directory / "history.arrows").write_bytes(carrier)
    with pa.ipc.open_stream(carrier) as reader:
        assert list(reader) == [batch]
    history_observation = expected(batch, nodes, source, ranges, encodings, expanded)
    charge = 56 + 28
    add("history-default", schema, wire, source, history_observation, cap=total)
    add("history-at-cap", schema, wire, source, history_observation, cap=total, work_cap=charge)
    add("history-below-cap", schema, wire, source, f"historyWorkLimit {charge} {charge - 1}",
        cap=total, work_cap=charge - 1)
    add("blocks-at-cap", schema, wire, source, history_observation, block_cap=7)
    add("blocks-below-cap", schema, wire, source, "blockLimit 7 6", block_cap=6)
    # A bad suffix in the earlier frame would fail if decoded before the later buffer is budgeted.
    history_pieces[1] += b"\0"
    rejected("history-before-codec", f"historyWorkLimit {charge} {charge - 1}",
             changed_pieces=history_pieces, cap=total, work_cap=charge - 1)

    rejected("lz4-default", "metadata (unsupportedCodec 0)", codec=0)
    rejected("unknown-codec", "metadata (unsupportedCodec 9)", codec=9)
    rejected("unknown-method", "metadata (unsupportedMethod 1)", method=1)
    rejected("variadic-count", "metadata (metadata (unsupported (variadicBuffers)))", counts=(1,))
    rejected("node-count", "metadata (nodeCount 3 2)", changed_nodes=nodes[:-1])
    rejected("descriptor-count", "metadata (descriptorCount 7 6)", change_layout=lambda r: r[:-1])
    rejected("node-length", "body (malformed (batchLayout))", changed_nodes=[(1, 0), *nodes[1:]])
    rejected("short-body", "body (malformed (truncated))", change_body=lambda b: b[:-1])
    rejected("extra-body", "body (malformed (bodyLength))", change_body=lambda b: b + bytes(8))
    rejected("overlap", "body (malformed (batchLayout))", change_layout=lambda r: [*r[:2], r[1], *r[3:]])
    rejected("out-of-range", "body (malformed (batchLayout))",
             change_layout=lambda r: [*r[:-1], (r[-1][0], r[-1][1] + 16)])
    rejected("unaligned-range", "body (malformed (batchLayout))",
             change_layout=lambda r: [*r[:-1], (r[-1][0] + 1, r[-1][1])])
    rejected("short-prefix", "buffer 1 (truncatedPrefix 7)", changed_pieces=replace(1, b"\xff" * 7))
    rejected("invalid-negative", f"buffer 1 (invalidLengthWord {(1 << 64) - 2})",
             changed_pieces=replace(1, length_word(-2)))
    rejected("no-frame", "buffer 1 (zstd (frame (truncated)))", changed_pieces=replace(1, length_word(8)))
    rejected("truncated-frame", "buffer 1 (zstd (frame (truncated)))", changed_pieces=replace(1, pieces[1][:-1]))
    rejected("long-declaration", "buffer 1 (expandedLength 9 8)", changed_pieces=replace(1, length_word(9, raw_frame(int_data))))
    rejected("short-declaration", "buffer 1 (zstd (frame (outputLimit)))",
             changed_pieces=replace(1, length_word(7, raw_frame(int_data))))
    rejected("frame-suffix", "buffer 1 (zstd (frame (trailingInput)))", changed_pieces=replace(1, pieces[1] + b"\0"))
    rejected("second-frame", "buffer 1 (zstd (frame (trailingInput)))",
             changed_pieces=replace(1, pieces[1] + raw_frame(b"")))
    dictionary_frame = bytes.fromhex("28b52ffd210108") + zstd_block(0, 8, int_data, last=True)
    rejected("dictionary-frame", "buffer 1 (zstd (frame (unsupportedDictionary 1)))",
             changed_pieces=replace(1, length_word(8, dictionary_frame)))
    rejected("aggregate-limit", f"expansionLimit {total} {total - 1}", cap=total - 1)
    rejected("aggregate-before-codec", f"expansionLimit {total} {total - 1}",
             changed_pieces=replace(1, length_word(8, b"invalid")), cap=total - 1)
    rejected("typed-offsets", "column 1 (malformed (stringOffsets))",
             changed_pieces=replace(3, length_word(-1, struct.pack("<iii", 0, 3, 2))))
    rejected("typed-utf8", "column 1 (malformed (invalidUtf8))",
             changed_pieces=replace(4, length_word(-1, b"\xff\xff")))


def canonical_error(text):
    # Keep constructor names, nesting and numeric arguments from Lean's Repr.
    names = re.sub(r"\b(?:\w+\.)+(\w+)\b", r"\1", " ".join(text.split()))
    return re.sub(r"\((\w+)\)", r"\1", names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="destination for fixtures and the Lean results")
    directory = parser.parse_args().directory.resolve()
    assert sys.byteorder == "little"
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert flatbuffers.__version__ == "25.12.19"
    directory.mkdir(parents=True, exist_ok=True)
    cases = {}

    def add(name, schema, record, body, observation, cap=CAP, work_cap=None, legacy=None,
            block_cap=None, name_cap=None):
        assert name not in cases
        for suffix, data in [("schema", schema), ("record", record), ("body", body)]:
            (directory / f"{name}.{suffix}").write_bytes(data)
        if legacy is None and isinstance(observation, dict):
            legacy = ["ok", "unsupported (compression)", "metadata (unsupported (compression))"]
        limits = [cap, work_cap, block_cap, name_cap]
        cases[name] = limits, observation, legacy

    compressed_count = genuine(add, directory)
    independent(add, directory)
    (directory / "cases.tsv").write_text("".join(
        "\t".join([name, *("-" if cap is None else str(cap) for cap in limits)]) + "\n"
        for name, (limits, _, _) in cases.items()
    ))
    result = subprocess.run(
        [LAKE, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run", DRIVER, directory],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (directory / "lean.jsonl").write_text(result.stdout)
    if result.returncode:
        sys.exit(result.stdout)
    results = {entry["case"]: entry for entry in map(json.loads, result.stdout.splitlines())}
    assert results.keys() == cases.keys()
    for name, (_, expectation, legacy) in cases.items():
        entry = results[name]
        saw = entry["outcome"]
        if isinstance(expectation, str):
            assert isinstance(saw, str) and canonical_error(saw) == canonical_error(expectation), (name, saw, expectation)
        else:
            assert saw == expectation, (name, saw, expectation)
        if legacy is not None:
            observed = [canonical_error(entry[key]) for key in ("primitiveSchema", "primitiveRecord", "mixed")]
            assert observed == list(map(canonical_error, legacy)), (name, observed, legacy)
    for name in ("pyarrow-zstd.arrows", "pyarrow-plain.arrows", "independent.arrows", "history.arrows"):
        print(f"{hashlib.sha256((directory / name).read_bytes()).hexdigest()}  {name}")
    accepted = sum(isinstance(case[1], dict) for case in cases.values())
    print(f"PyArrow {pa.__version__}: {compressed_count} genuinely compressed buffers, "
          f"{accepted} exact batch observations, {len(cases) - accepted} typed rejection cases.")


if __name__ == "__main__":
    main()
