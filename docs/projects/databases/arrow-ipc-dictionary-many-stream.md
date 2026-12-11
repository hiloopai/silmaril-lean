# Checked Arrow IPC streams with a list of dictionaries

`Silmaril.Formats.Arrow.Dictionary.Stream.Many.read` admits a nonempty list
of flat Utf8 dictionary fields with distinct signed 64-bit IDs and signed
Int32 indices. The input is a modern, little-endian, uncompressed V5 stream
with one full base per ID, followed by records and exact EOS. Bases can
arrive in any order. Both records and EOS require all declared bases.
[Reader](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Defs.lean) ·
[Arrow IPC stream format](https://arrow.apache.org/docs/format/Columnar.html#ipc-streaming-format)

The [multi-dictionary delta reader](arrow-ipc-dictionary-many-delta-stream.md)
also admits append updates after all bases.

The trace contains fields in schema order, accepted bases by ID in arrival
order, and batches in wire order. Each batch has one typed column per field
in schema order. Its nullable indices and expanded values distinguish an
absent index from a present index that selects a null dictionary cell.
A post-Schema refusal keeps the completed prefix and reports the first
failed frame's zero-based ordinal and absolute byte offset. Refusals
include undeclared IDs, duplicate bases, missing bases, deltas, invalid
column layouts and indices, and incorrect EOS extent.

`Limits.stream` supplies the field, metadata, body, wire, entry, row and
record-count limits. Metadata node and descriptor vectors after Schema are
also capped by the actual width. A record must have exactly one node and
two buffer descriptors per field. The entry budget is shared across
all bases and the row and batch budgets are shared across all records.

`Limits.work` additionally caps the structural work on an input. For schema
width `n`, the schema charges `1 + n + n²` for its frame, fields and distinct
ID check. Every base frame charges `1 + 6n` for framing, metadata and ID scans,
plus its entry count before body decode. Binding the bases in schema order
charges `n + n²` plus the cumulative entry count. The reader then reuses
those arrays for every record. Each record or EOS probe charges `1 + 5n`.
a record also charges `n × rows` before decoding the body. These guards
bound the linear ID scans and count empty records and bases in the work
budget. The byte limits also constrain metadata and Utf8 bodies.

The Lean wire theorem connects the bases and ordered records to contiguous
original frames and accounts for the first failed step or exact EOS. Each
record's physical columns use their schema IDs. Accepted bases have
distinct IDs, so a permutation of their arrival order gives the same
lookup by ID. [Theorems](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Thms.lean)

Pinned PyArrow 26.0.1 produces four dictionaries of lengths 4, 2, 1 and 0
with nullable indices and a required column. Both readers accept the original
and permuted base order. Native tests cover all 24 permutations and localize
duplicate, missing and unknown base refusals, which the PyArrow oracle also
checks. [Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Producer and oracle](../../../scripts/arrow-ipc-dictionary/fixtures.py) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Many.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
python -I scripts/arrow-ipc-dictionary/fixtures.py
```

## Writer

`Dictionary.Stream.Many.Writer.emit` takes a list of field and full-base
pairs in schema order, each record's list of nullable Int32 index columns,
and a base frame order. The order must contain each schema ID exactly once.
Each record has one index column of the same length per field. The writer
checks field nullability and each index against its own base.
[Writer](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Writer/Defs.lean)

Preflight uses the reader's field, wire, entry, row, batch, metadata, body
and structural work limits. Successful output recovers the caller's exact
schema, bases in the requested wire order, and typed batches through EOS.
The base-order theorem proves that successful permutations preserve every
lookup by ID and all ordered typed batches.
[Theorems](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Writer/Thms.lean)

The native suite emits two four-column streams at the shared limits, using
schema order and a permuted order. They include nullable indices, a nullable
dictionary cell, a required index column, an empty base and an empty record.
The writer refuses both the entry and work caps one below those accepted
limits. Pinned PyArrow 26.0.1 checks both files' bytes, signed schema and
frame IDs, exact EOS, and schema-ordered indices and values.
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Writer/Tests.lean) ·
[PyArrow oracle](../../../tests/formats/arrow-ipc/read_writer_fixtures.py)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms
out=$(mktemp -d)
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures "$out"
python -I tests/formats/arrow-ipc/read_writer_fixtures.py "$out" --streams
```
