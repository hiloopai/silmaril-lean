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
[Public theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Thms.lean)

PyArrow 26.0.1 independently produces and rereads
`file-mixed-dictionary-utf8-int32.arrow` with six interleaved fields and
three batches, including a zero-row batch. The separately pinned
`file-mixed-dictionary-utf8-int32-reordered.arrow` relocates complete
frames and permutes both footer vectors. PyArrow reads both fixtures
by ordinal and checks their sequential results. A bad-offset mutation
in footer record 1 preserves the earlier batch and leaves record 2
readable. Native controls also exercise incorrect footer schema,
metadata extents, overlap and dictionary coverage.
[Producer and oracle](../../../scripts/arrow-ipc-dictionary/fixtures.py)

## Checked writer

`Dictionary.File.Mixed.Writer.emit` takes mixed stream writer fields and
record columns in caller order. Each dictionary field supplies its full base.
The file writes the schema, full bases in schema order, caller-ordered
records, EOS and the footer. The two footer vectors describe the same
physical frames and preserve their respective orders.

Before encoding, the writer checks shape, nullability, signed UTF-8
offsets, UTF-8 byte totals, and each index against its field's base.
It reserves the reader's shared limits, including padded dictionary
bytes, all record arities, physical layout work, and the full footer.
The public indexed reader checks the assembled bytes against the planned
schema and extents. The Lean round-trip theorem recovers exact bases,
original physical columns and typed batches by ordinal and proves
agreement with sequential observation.
[Writer theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Writer/Thms.lean)

PyArrow 26.0.1 independently reads
`mixed-utf8-int32-dictionary-writer.arrow`. It checks six interleaved
fields with dictionary IDs 17 and 2, three batches including a zero-row
batch, multibyte and empty strings, signed Int32 values and nulls.
The oracle also compares the footer descriptors to the original frame
offsets and extents. The 3,434-byte file has SHA-256
`105378999fdff75b86939ad7a81e38582a31fa93e1a8d9a4bd191e3c30039173`.

```sh
lake build arrow_ipc_metadata_tests
mkdir -p /tmp/arrow-file-writer-fixtures
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/arrow-file-writer-fixtures
python -I tests/formats/arrow-ipc/read_writer_fixtures.py /tmp/arrow-file-writer-fixtures --files
```

## Signed dictionary index widths

`Dictionary.File.Mixed.Signed.readIndex` is an opt-in file reader for
the same flat Utf8 and signed Int32 values, with signed Int8, Int16,
Int32 or Int64 indices chosen independently for each dictionary field.
Each distinct ID requires exactly one full Utf8 base. The file profile
is uncompressed Arrow V5 and accepts full bases only.

Opening checks the footer and embedded schema, including index widths,
then validates the physical extents and EOS independently of footer
order. It charges cumulative record work at the field count plus the
sum of index widths in bytes per row, matching the signed stream reader.
Selected records use the shared signed body decoder and the base for
each field's schema ID. Body errors carry the absolute frame offset and,
for column or index errors, the schema position.

`readBatchAt_field` identifies the node and each buffer's exact byte
span in the original input. `readBatchAt_slot` identifies the full
width-sized little-endian word and the validity result for a selected
slot. `observe_indexed` and `observe_failure` relate ordinal reads to
the completed prefix and the first error.
[Public theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Signed/Thms.lean)

PyArrow 26.0.1 produces and independently reads
`file-mixed-signed-dictionary-indices.arrow`, with all four widths,
six interleaved fields and three batches including a zero-row batch.
The separately pinned `file-mixed-signed-dictionary-indices-reordered.arrow`
is a synthetic relocation of complete frames with permuted footer vectors.
Its second footer record lies physically first. In a separate in-memory
mutation of that record, both readers report the Int64 value `4294967296`
as out of range and still read the earlier footer record. The native
reader also preserves that batch in its sequential failure prefix.
[Producer and oracle](../../../scripts/arrow-ipc-dictionary/fixtures.py)

### Checked signed-width writer

`Dictionary.File.Mixed.Signed.Writer.emit` takes the signed stream
writer's field and column types. The caller supplies a full Utf8 base
per dictionary field, a signed index column for that field in each batch,
and ordinary values for the plain columns. The file writes the schema,
full bases in schema order, records in caller order, EOS and both footer
vectors.

Preflight checks each index's signed wire representability and the bounds
of its own base before wire allocation. The file also checks nullability,
equal row counts, signed Utf8 offsets and the reader's width-dependent
work and byte budgets. A successful write recovers both footer vectors
and exact extents, the supplied schema widths and bases, and the original
signed slots and typed values at every record ordinal. Sequential
observation agrees with all selected reads.
[Writer theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Signed/Writer/Thms.lean)

PyArrow 26.0.1 reads all four widths in the same file with three batches,
including a zero-row batch. The oracle compares indexed and sequential
results against the independent PyArrow file producer and checks every
footer descriptor and width-specific extent. The 5,658-byte
`mixed-signed-dictionary-writer.arrow` has SHA-256
`0ca111cf6d43e889ede8b3c7bffe9bc485e12396da2211aa49e013eb76e878e8`.
The native tests also refuse index `128` for a signed Int8 field with
a 129-entry base.
[Readback oracle](../../../tests/formats/arrow-ipc/read_writer_fixtures.py)

## Signed and unsigned dictionary index widths

`Dictionary.File.Mixed.Integer.readIndex` is the opt-in indexed reader
for signed or unsigned 8-, 16-, 32- and 64-bit dictionary indices in
the same uncompressed flat V5 profile. Plain fields are Utf8 or signed
Int32. Each distinct dictionary ID requires exactly one full Utf8 base.

The file reader uses the same signedness-aware schema and body decoder
as the stream reader. It checks the original footer and embedded schema,
including the signedness and width of each field. The shared file checks
validate exact frame extents, EOS, and cumulative dictionary, row and
work budgets before loading bases. Physical placement is checked
independently of each footer vector's order.

Theorems connect the selected footer ordinal to the original frame,
field buffers, and full width-sized little-endian slot. A live unsigned
slot keeps the complete nonnegative integer. Dictionary values expand
against the base identified by the schema ID. Indexed and sequential
reads agree through the first refusal, including its absolute offset
and the earlier successful fields for a localized column error.
[Public theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Integer/Thms.lean)

PyArrow 26.0.1 produces and reads the pinned
`file-mixed-integer-dictionary-indices.arrow` with all four unsigned
widths, a signed Int8 dictionary, plain Utf8 and Int32, and three
batches. UInt8 index 128 selects the last cell of a 129-entry base.
The separately pinned `file-mixed-integer-dictionary-indices-reordered.arrow`
is a synthetic relocation of intact frames and permutation of both
footer vectors. Its second footer record comes first physically.

A further in-memory mutation writes UInt64 `9223372036854775809` to
that record. Both readers preserve access to the earlier footer batch
and reject the invalid row. PyArrow exposes the full positive index
in the array and prints its signed interpretation in the validation
diagnostic. The native reader reports the full unsigned value.
[Producer and oracle](../../../scripts/arrow-ipc-dictionary/fixtures.py)

### Checked signed and unsigned file writer

`Dictionary.File.Mixed.Integer.Writer.emit` takes ordered fields
and record columns, with one full Utf8 base per dictionary ID.
Each dictionary field declares its own width and signedness. The
file contains the schema, bases in schema order, caller-ordered
records, EOS, and both footer vectors.

The writer uses the stream preflight and encoder to check mathematical
wire representability separately from each live index's base bounds.
It reserves the width-based file budgets and complete footer before
allocating wire buffers. Theorems show that the public reader recovers
the exact planned footer descriptors and extents, declared schema
widths and signedness, full bases, original integer slots and typed
batches. Indexed and sequential reads agree by footer ordinal.
[Writer theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Integer/Writer/Thms.lean)

PyArrow 26.0.1 reads the 6,354-byte
`mixed-integer-dictionary-writer.arrow` with all four unsigned widths,
signed fields, and three batches including a zero-row batch. The
oracle checks the embedded and footer schemas, exact frame descriptors
and index extents, and UInt8 index 128. Native tests accept UInt8 index
255 and reject 256 in a 257-entry base. The emitted file has SHA-256
`53eda3a2d4fe4ec45210c81b54b1e13a4487f9cb130a3717111bc68a54ace382`.
[Readback oracle](../../../tests/formats/arrow-ipc/read_writer_fixtures.py)
