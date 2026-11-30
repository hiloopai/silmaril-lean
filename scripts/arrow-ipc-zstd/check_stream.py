#!/usr/bin/env python3
"""Compare bounded, exact-EOS Zstd IPC traces against PyArrow 26.0.1."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys

import flatbuffers
import pyarrow as pa

# Reuse the standalone oracle's independent FlatBuffers inspector and builder.
oracle = runpy.run_path(str(Path(__file__).with_name("check.py")))
SCHEMA = oracle["SCHEMA"]
EOS = oracle["EOS"]
ROOT = oracle["ROOT"]
canonical_error = oracle["canonical_error"]
records_view = oracle["record_view"]


def frame_work(frame, declared):
    """Read RFC 8878 block extents and reproduce the documented charge."""
    assert frame[:4] == bytes.fromhex("28b52ffd")
    flags = frame[4]
    single = bool(flags & 32)
    pos = 5
    if not single:
        window_byte = frame[pos]
        base = 1 << (10 + (window_byte >> 3))
        window = base + (base // 8) * (window_byte & 7)
        pos += 1
    assert flags & 3 == 0  # Dictionary-free fixture.
    size_code = flags >> 6
    size_width = (1 << size_code) if size_code else int(single)
    if single:
        window = int.from_bytes(frame[pos:pos + size_width], "little") + (256 if size_code == 1 else 0)
    pos += size_width
    blocks = history = entropy = retained = 0
    while True:
        bits = int.from_bytes(frame[pos:pos + 3], "little")
        kind, size = (bits >> 1) & 3, bits >> 3
        assert kind != 3
        blocks += 1
        history += retained * (5 if kind == 2 else 2)
        if kind == 2:
            entropy += 65536 + declared + min(131072 // 3, declared // 3)
        output_bound = min(window, 131072) if kind == 2 else size
        retained = min(window, declared, retained + output_bound)
        pos += 3 + (1 if kind == 1 else size)
        if bits & 1:
            assert pos + (4 if flags & 4 else 0) == len(frame)
            return blocks, history, entropy


def record_charge(rows, width, descriptors, body):
    expanded = compressed = blocks = history = entropy = 0
    for offset, length in descriptors:
        if not length:
            continue
        word, = struct.unpack_from("<q", body, offset)
        payload = body[offset + 8:offset + length]
        if word == -1:
            expanded += len(payload)
        else:
            expanded += word
            compressed += len(payload)
            b, h, e = frame_work(payload, word)
            blocks += b
            history += h
            entropy += e
    return [rows, width * rows, expanded, compressed, blocks, history, entropy]


def producer_batch(rows, phase):
    samples = ["", "é", "雪とé", "arrow/column-buffer/", "δ: validity, offsets, and bytes"]
    return pa.RecordBatch.from_arrays([
        pa.array([-17 + phase if i % 7 else 2147483647 for i in range(rows)], type=pa.int32()),
        pa.array([None if (i + phase) % 17 == 0 else samples[(i + phase) % len(samples)] * (i % 11)
                  for i in range(rows)], type=pa.string()),
        pa.array([-2147483648 if i % 3 else 9 + phase for i in range(rows)], type=pa.int32()),
    ], schema=SCHEMA)


def history_carrier():
    data = struct.pack("<ii", -17, 30)
    # One single-segment frame, with a four-byte raw block followed by a last raw block.
    frame = bytes.fromhex("28b52ffd2008") + bytes([32, 0, 0]) + data[:4] + bytes([33, 0, 0]) + data[4:]
    literal = lambda data: oracle["length_word"](-1, data)
    descriptors, body = oracle["place"]([
        b"", oracle["length_word"](8, frame), literal(b"\x01"), literal(struct.pack("<iii", 0, 2, 2)),
        literal("é".encode()), b"", literal(struct.pack("<ii", 9, -7)),
    ])
    schema = oracle["framed"](oracle["schema_metadata"]())
    record = oracle["framed"](oracle["record_metadata"]([(2, 0), (2, 1), (2, 0)], descriptors, len(body)),
                              body)
    return schema + record + record + EOS


def inspect(carrier):
    frames = list(oracle["messages"](carrier))
    schema_span = 8 + len(frames[0][1])
    offset = schema_span
    records = []
    with pa.ipc.open_stream(carrier) as reader:
        fields = [[f.name, f.nullable, "int32" if f.type == pa.int32() else "utf8"] for f in reader.schema]
        for batch, (tag, metadata, body) in zip(reader, frames[1:], strict=True):
            assert tag == 3
            rows, nodes, descriptors, table = records_view(metadata)
            compression = oracle["follow"](metadata, oracle["slot"](metadata, table, 3))
            assert oracle["scalar"](metadata, compression, 0, "b") == 1
            assert oracle["scalar"](metadata, compression, 1, "b") == 0
            assert rows == batch.num_rows and len(nodes) == len(fields)
            end = offset + 8 + len(metadata) + len(body)
            records.append({
                "offset": offset, "endOffset": end, "metadataBytes": len(metadata), "rows": rows,
                "columns": [column.to_pylist() for column in batch.columns],
                "charge": record_charge(rows, len(fields), descriptors, body),
            })
            offset = end
    assert offset == len(carrier) - len(EOS)
    return {"fields": fields, "records": records, "termination": ["eos", offset]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    target = args.directory.resolve()
    target.mkdir(parents=True, exist_ok=True)
    binary = ROOT / ".lake/build/bin/arrow_ipc_zstd_resource"
    assert sys.byteorder == "little"
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert flatbuffers.__version__ == "25.12.19"

    batches = [producer_batch(200, 0), producer_batch(0, 0), producer_batch(163, 3)]
    raw = oracle["write_stream"](batches, "zstd")
    plain = oracle["write_stream"](batches, None)
    history = history_carrier()
    reference = inspect(raw)
    reference_history = inspect(history)
    assert [len(r["columns"][0]) for r in reference["records"]] == [200, 0, 163]
    assert reference["records"][0]["charge"][4] >= 2 and reference["records"][2]["charge"][6] > 0
    assert [r["charge"][5] for r in reference_history["records"]] == [8, 8]
    observed = {}

    def run(name, carrier, resource="default", cap=0):
        path = target / f"{name}.arrows"
        path.write_bytes(carrier)
        result = subprocess.run([binary, "--stream", path, resource, str(cap)], check=True, capture_output=True,
                                text=True)
        observed[name] = json.loads(result.stdout)
        return observed[name]

    def accepted(name, carrier, spec, resource="default", cap=0):
        value = run(name, carrier, resource, cap)
        assert value["stream"] == spec, name
        return value

    def refusals(name, carrier, ordinal, offset, cause, *, prefix=None, resource="default", cap=0):
        if prefix is None:
            prefix = reference["records"][:ordinal]
        result = run(name, carrier, resource, cap)["stream"]
        assert result["fields"] == reference["fields"] and result["records"] == prefix, name
        tag, index, position, error = result["termination"]
        assert (tag, index, position) == ("failed", ordinal, offset), (name, result["termination"])
        actual = canonical_error(error)
        assert actual == canonical_error(cause), (name, actual, cause)

    outcome = accepted("pyarrow-zstd", raw, reference, "wire", len(raw))
    assert canonical_error(outcome["ordinary"]) == "unsupported compression"
    value = run("pyarrow-plain", plain)
    assert value["ordinary"] == "ok"
    assert value["stream"]["records"] == []
    assert canonical_error(value["stream"]["termination"][3]) == "batch (metadata missingCompression)"

    first, empty, last = reference["records"]
    eos = reference["termination"][1]
    schema_end = first["offset"]
    schema_only = raw[:schema_end] + EOS
    accepted("schema-only", schema_only,
             {"fields": reference["fields"], "records": [], "termination": ["eos", schema_end]}, "batches", 0)
    refusals("last-metadata-short", raw[:last["offset"] + 8 + last["metadataBytes"] - 1], 2, last["offset"],
             "envelope (malformed truncated)")
    refusals("last-body-short", raw[:last["endOffset"] - 1], 2, last["offset"], "body (malformed truncated)")
    refusals("short-eos", raw[:-1], 3, eos, "envelope (malformed truncated)")
    refusals("missing-eos", raw[:-8], 3, eos, "envelope (malformed truncated)")
    refusals("after-eos", raw + b"x", 3, eos, "trailingBytes")
    refusals("second-schema", raw[:schema_end] + raw, 0, schema_end,
             "batch (metadata (metadata (unsupported (messageKind 1))))")
    refusals("batch-cap-includes-empty", raw, 2, last["offset"], "batchLimit", resource="batches", cap=2)

    for index, resource, error in [
        (0, "rows", "batch (body (limit totalRows))"),
        (1, "cells", "batch (body (limit totalCells))"),
        (2, "expanded", "batch (expansionLimit {last} {remaining})"),
        (3, "compressed", "batch (compressedBytesLimit {last} {remaining})"),
        (4, "blocks", "batch (blockLimit {last} {remaining})"),
        (6, "entropy", "batch (entropyWorkLimit {last} {remaining})"),
    ]:
        prior = first["charge"][index] + empty["charge"][index]
        charge = last["charge"][index]
        assert prior > 0 and charge > 0
        accepted(f"exact-{resource}-cap", raw, reference, resource, prior + charge)
        refusals(f"aggregate-{resource}", raw, 2, last["offset"],
                 error.format(last=charge, remaining=charge - 1), resource=resource, cap=prior + charge - 1)

    accepted("two-multiblock-records", history, reference_history, "history", 16)
    h1, h2 = reference_history["records"]
    refusals("aggregate-history", history, 1, h2["offset"], "batch (historyWorkLimit 8 7)",
             prefix=[h1], resource="history", cap=15)
    assert canonical_error(run("wire-limit", raw, "wire", len(raw) - 1)["stream"]) == (
        f"wireLimit {len(raw)} {len(raw) - 1}"
    )
    assert canonical_error(run("missing-schema", EOS)["stream"]) == "envelope (malformed schemaOrder)"

    late = bytearray(raw)
    record_start = last["offset"] + 8
    record_end = record_start + last["metadataBytes"]
    _, _, descriptors, _ = records_view(raw[record_start:record_end])
    descriptor_index, (buffer_offset, _) = next((i, d) for i, d in enumerate(descriptors) if d[1] > 8)
    struct.pack_into("<q", late, record_end + buffer_offset, -2)
    refusals("late-buffer-prefix", late, 2, last["offset"],
             f"batch (buffer {descriptor_index} (invalidLengthWord {(1 << 64) - 2}))")

    (target / "lean.json").write_text(json.dumps(observed, ensure_ascii=False, indent=2) + "\n")
    for name, carrier in [("pyarrow-zstd", raw), ("pyarrow-plain", plain), ("two-multiblock-records", history)]:
        print(f"{hashlib.sha256(carrier).hexdigest()}  {name}.arrows")
    print(f"PyArrow {pa.__version__}: {len(observed)} stream cases passed, including seven cumulative budget counters.")


if __name__ == "__main__":
    main()
