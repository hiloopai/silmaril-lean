# Indexed Arrow IPC files with flat values and dictionaries

`Dictionary.File.Mixed.readIndex` opens a bounded, uncompressed V5 file
with at least one plain value field and one dictionary field. Plain fields
can be Utf8 or signed Int32 in any schema order. Dictionary fields use
distinct IDs, Utf8 values and signed Int32 indices. Every declared ID
has exactly one full base.

The index checks the embedded schema against the footer schema, validates
the two footer block vectors, and checks the contiguous physical extents
and exact EOS. One physical layout check sorts by byte offset and keeps
the block's original role and ordinal. Base and record processing use
their respective footer orders. A record can precede its base physically.

The many-ID file limits bound wire bytes, metadata, per-message bodies,
dictionary entries and cumulative padded dictionary bytes, record rows
and counts, and structural work. Header and aggregate budget checks
precede all base decoding. Selected reads decode just the requested
record body using the shared mixed-field decoder and the loaded bases.

`Index.readBatchAt` selects a record by zero-based footer ordinal.
`Index.observe` reads in the same order and retains the completed prefix
through the first failing body. A body error reports its absolute frame
offset, and a field or index error also reports the schema field position.
The prefix length gives the first failed footer ordinal. Later selected
records remain independently readable.

The theorems identify the exact original footer, dictionary bodies and
record bytes. A selected field uses its own node and the buffer span
after all preceding field arities. Dictionary indices expand using
the base bound to the field's schema ID. Indexed reads agree with
sequential observation throughout the prefix and at the first error.
[Public theorems](../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Thms.lean)

PyArrow 26.0.1 independently produces and rereads
`file-mixed-dictionary-utf8-int32.arrow` with six interleaved fields and
three batches, including a zero-row batch. The separately pinned
`file-mixed-dictionary-utf8-int32-reordered.arrow` relocates complete
frames and permutes both footer vectors. PyArrow reads both fixtures
by ordinal and checks their sequential results. A bad-offset mutation
in footer record 1 preserves the earlier batch and leaves record 2
readable. Native controls also exercise incorrect footer schema,
metadata extents, overlap and dictionary coverage.
[Producer and oracle](../../scripts/arrow-ipc-dictionary/fixtures.py)
