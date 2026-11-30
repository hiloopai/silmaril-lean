# Checked Arrow IPC streams with ordinary Int32 and dictionary fields

`Dictionary.Stream.Mixed.read` opens modern uncompressed Arrow IPC V5
streams whose flat schema contains both signed Int32 value fields and
Utf8 dictionary fields with signed Int32 indices. Both kinds may appear
at any position. Dictionary IDs are distinct, and each declared ID has
one full base before records or EOS. Bases may arrive in any order.
The profile refuses deltas and full updates after the bases.

Each record uses one physical Int32 node and two buffers per field. The
reader checks the exact descriptor counts, equal row counts, per-field
nullability and physical bitmaps before applying the logical routes.
Ordinary values retain their signed Int32 values and nulls. Dictionary
columns retain their nullable indices and expand them using the matching
schema ID. A null index and an index selecting a null dictionary cell
remain distinguishable.

The stream uses the many-field wire, metadata, body, batch, cumulative
row, entry and work limits. Structural work uses the complete schema
width, including ordinary fields. The trace preserves completed bases
and records, and reports the first failed post-Schema ordinal and
absolute offset. Invalid dictionary indices also identify the ID and
row. Completion requires exact EOS.

The Lean proofs connect each observed batch to the original message and
body. They reify the original physical Int32 slots from the output, and
prove dictionary expansion against the schema ID in field order.
[Public theorems](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Thms.lean)

## Interoperability

PyArrow 26.0.1 independently produces and reads the pinned
`mixed-dictionary-int32.arrows` fixture with interleaved ordinary and
dictionary fields, signed boundary values, required fields, nullable
indices and three record batches including an empty batch. The oracle
also checks a labeled in-memory mutation that reverses the two base
frames. The unchanged field order, index columns and typed values agree
with the native reader.

Run the pinned producer and replay from the repository root.

```sh
python scripts/arrow-ipc-dictionary/fixtures.py
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
```

## Checked writer

`Dictionary.Stream.Mixed.Writer.emit` accepts the schema in field order
with one supplied full base per dictionary field, an explicit permutation
of the dictionary IDs, and record batches in caller order. Records tag each
column as plain Int32 values or dictionary indices. The writer checks the
whole physical width, equal row counts, required fields, the index range
for each dictionary, and the shared reader budgets before serializing
Schema, bases, records and EOS.

The writer returns bytes after the public mixed reader recovers the
declared schema, the exact bases in the requested order, the original
tagged columns and the reference typed batches through EOS.
[Round-trip theorem](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Writer/Thms.lean)

The native regression emits `mixed-int32-dictionary-writer.arrows` with base
IDs 2 and 7 in frame order, interleaved fields, and three batches including
an empty batch. PyArrow 26.0.1 checks the schema, both full bases, signed
plain values, nullable indices and expanded values independently. The
2,032-byte stream has SHA-256
`c3031d6528173fa66844cb10094a2448763f0d9558ff253986ed63e4160befed`.

```sh
lake build arrow_ipc_metadata_tests
mkdir -p /tmp/arrow-writer-fixtures
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-writer-fixtures
python -I tests/formats/arrow-ipc/read_writer_fixtures.py /tmp/arrow-writer-fixtures --streams
```
