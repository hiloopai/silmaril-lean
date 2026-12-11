# Recursive Arrow V5 Binary RecordBatch reader

`Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.readFirst` checks the
initial [Binary Schema frame](arrow-recursive-binary-schema.md) and the
following RecordBatch. `readFrame` accepts a checked declaration and an
explicit RecordBatch cursor. Both return the original checked frame and a
positional observation of its columns. The observation retains the row
count and every node's own validity and ancestor visibility. The reader
covers ordinary Binary, Boolean, signed Int32 and Int64, List, and Struct
in modern uncompressed little-endian V5 IPC.

The new batch capability supplies the Binary layout to the shared preorder
scanner. Schema admission is still independent. Each Binary FieldNode
consumes validity, signed 32-bit offsets, and data descriptors in order.
Signed and Boolean/signed profiles retain their two-descriptor-per-field
metadata bound. The Binary profile allows up to three and consumes exactly
the original node and buffer vectors. Metadata, body, row, field, depth,
and aggregate physical slot checks bound the work before materializing
the column observation.

For a Binary column the reader checks the initial offset and each
adjacent word pair using the flat Binary window checker. Offsets are
nonnegative, monotone, and bounded by the declared data buffer, including
windows hidden by a null ancestor or a null slot. A visible valid slot
returns its opaque byte slice. Equal endpoints give a present empty
value, while hidden and null slots have no observed bytes. The original
validity and ancestor visibility bits distinguish those two cases.
Nonzero initial offsets and unused buffer tails are admitted as in the
flat Binary reader. Zero-row Binary accepts an in-bounds initial word, or
empty offset and data descriptors. List retains its existing initial-zero
and child-length checks, including at zero rows.

`readFirst_wire` and `readFrame_wire` bind observations to the exact
original metadata, preorder partition, and absolute buffer spans.
`Batch.First.wire` binds the first RecordBatch cursor to the original
Schema frame. `BinaryWire.value_at` reaches the ordered slot witness;
`SlotWire.absolute` identifies both original offset words and, when
present, the exact bytes at the absolute data window. The shared
`PresenceWire` relates validity bits to the original bitmap and checks
the declared null count and required visible slots.

This is a single-batch read profile for opaque bytes. The prior readers
keep their admissions. The [strict stream reader](arrow-recursive-binary-stream.md)
composes the same frame checks with the original cursor chain and EOS.
Other binary layouts, text, compression, writers, and format bridges are
outside this profile.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-binary-batch-oracle/Axioms.lean
python3 scripts/arrow-recursive-binary-batch-oracle/check.py
~~~

The pinned CPython and PyArrow oracle independently reads original V5
descriptors, validity bits, Binary offsets and windows, and the signed
and Boolean siblings. It compares each typed observation with PyArrow.
Its nested carrier includes required and nullable Binary, hidden
nonempty bytes, nulls, present empty values, empty Lists, Boolean bits
across a byte boundary, signed extrema, and a physical zero-row
RecordBatch. Labeled controls exercise omitted offsets at zero rows,
invalid offset words and descriptor extents, null counts, budget limits,
and the original predecessor admissions.

[Fixture pins](../../../scripts/arrow-recursive-binary-batch-oracle/fixtures.json)
