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
