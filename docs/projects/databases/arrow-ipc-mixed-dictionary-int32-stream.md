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
[Public theorems](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Thms.lean)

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
[Round-trip theorem](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Writer/Thms.lean)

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

## Mixed Utf8, Int32 and dictionary reader

`Dictionary.Stream.Mixed.Utf8.read` accepts flat uncompressed V5 schemas
containing at least one plain value field and one dictionary field. Plain
fields can be Utf8 or signed Int32 in any order. Each distinct dictionary
ID has a single full Utf8 base and signed Int32 indices. Bases precede
records and may arrive in any order.

A record consumes one node per field. A plain Utf8 field uses validity,
offsets and data. Plain Int32 and dictionary indices each use validity and
values. The physical layout check requires the exact total descriptor
count, aligned body extents, equal row counts and per-field nullability.
The decoder then consumes each field's descriptor span in schema order,
checks Utf8 offsets even for null slots, and expands dictionary indices
against the base bound to the schema ID.

The trace retains completed bases and batches. A failed record reports
its post-Schema ordinal and absolute frame offset. A value or index error
also reports the zero-based schema field position. The wire theorems
identify the original body and prove that the buffer span for a selected
field begins after the sum of the preceding field arities.
[Reader and theorems](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Utf8/Thms.lean)

PyArrow 26.0.1 produces and rereads `mixed-dictionary-utf8-int32.arrows`.
The 2,432-byte stream has two fields of each kind and three batches
including an empty batch. Its UTF-8 values include multibyte text, empty
strings and nulls. SHA-256 is
`611fb37258558eb1fcf4dc360f521ef34ca00007ede4516ac3a2c6449de8a081`.
Native mutations of the final batch exercise offset, layout and ID-specific
index refusals while checking that both earlier batches are preserved.

## Checked mixed Utf8, Int32 and dictionary writer

`Dictionary.Stream.Mixed.Utf8.Writer.emit` takes caller-ordered schema
fields and record columns. Each dictionary field supplies its full base,
and the caller chooses a permutation of the declared IDs as the base
frame order. Record columns distinguish strings, signed Int32 values
and dictionary indices.

The writer checks column shape and nullability, Utf8 byte totals and
signed offset representability, and index bounds against the field's
base before serialization. It reserves the reader's shared wire,
entry, row, batch and work budgets using the schema's two- and
three-buffer arities. On success the public reader recovers the exact
schema, ordered bases, the original physical values and null slots,
and the typed batches through EOS.
[Round-trip theorem](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Utf8/Writer/Thms.lean)

The native fixture `mixed-utf8-int32-dictionary-writer.arrows` interleaves
two fields of each kind, writes bases 2 and 17 in that order, and has
batches of four, zero and two rows. PyArrow 26.0.1 independently checks
the field types, signed values, dictionaries, indices, strings and nulls.
The 2,720-byte stream has SHA-256
`acaabcdfed557a56425eb2ab1e6a7df05aaf7fd7f2894d2e19e53839bebc3af9`.
The writer-fixture commands above also emit and read this stream.
