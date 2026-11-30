# Checked Arrow IPC stream with two dictionaries

`Silmaril.Formats.Arrow.Dictionary.Stream.Two.read` admits a modern,
little-endian, uncompressed V5 stream whose Schema declares exactly two
flat Utf8 dictionary fields with distinct signed 64-bit IDs and signed
Int32 indices. It preserves field names, nullability and ordered flags.
The [single-ID strict, append and replacement profiles](arrow-ipc-dictionary-stream.md)
have separate entry points.
[Reader](../../Silmaril/Formats/Arrow/Dictionary/Stream/Two/Defs.lean) ·
[Arrow IPC stream format](https://arrow.apache.org/docs/format/Columnar.html#ipc-streaming-format)

Both full bases must arrive before any record or EOS, in either order.
A complete pair followed by EOS admits zero records. The trace holds the
loaded dictionaries in schema order, then ordered batches of two typed
columns. Each physical index column expands through its own schema ID.
The trace retains nullable indices separately from expanded nullable values,
so an absent index and a valid index selecting a null entry remain distinguishable.
Layout validation checks both nodes and their descriptors as one record.

Wire length and carrier shape are checked before the schema. Per-message
metadata, body and row limits apply throughout. The two bases share an entry
limit and records share row and batch limits. Empty records consume a batch
slot. After the Schema, a refusal reports the zero-based frame ordinal and
absolute byte offset with any completed dictionaries and batches. Refusals
include missing bases, duplicate bases, undeclared IDs, delta frames,
invalid indices and incorrect EOS extent. A duplicate schema ID fails at open.
This profile covers full bases and records only.

The Lean wire theorem traces each base and record to contiguous original
frames through exact EOS or the first failed position. The batch theorem
identifies each original base by its schema ID and connects both ordered
index columns to their corresponding reference expansions.
[Theorems](../../Silmaril/Formats/Arrow/Dictionary/Stream/Two/Thms.lean)

Pinned PyArrow 26.0.1 produces a stream with distinct dictionaries, null cells
and indices, non-ASCII values and an empty middle batch. PyArrow and the
native reader observe the same columns in both base-frame orders. The native
suite also exercises malformed frames and the existing single-ID readers.
[Fixture hashes](../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Native tests](../../Silmaril/Formats/Arrow/Dictionary/Stream/Two/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Two.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Two.Thms
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
python -I scripts/arrow-ipc-dictionary/fixtures.py
```
