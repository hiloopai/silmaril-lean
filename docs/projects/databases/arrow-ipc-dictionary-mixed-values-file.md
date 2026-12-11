# Indexed Arrow IPC V5 mixed dictionary values

`Dictionary.File.Mixed.Values.readIndex` opens flat little-endian,
uncompressed V5 files with plain Utf8 and signed Int32 fields and dictionary
fields whose values are Utf8 or signed Int32. Each distinct dictionary ID
requires one full base. Index widths and signedness come from each field's
declaration and use the same decoder as the
[mixed-value stream reader](arrow-ipc-dictionary-mixed-values-stream.md).

The footer schema must equal the parsed opening Schema. The reader checks
the bounded descriptor vectors, exact metadata and body extents, physical
overlap, and EOS before loading any base. Shared entry, padded dictionary
byte, row, frame, and work limits apply across IDs and records. It routes each
base through its declared value layout and keeps the bases in dictionary
footer order. Selected records decode on demand in record-footer order.
Physical offsets determine buffer locations and error locations. Footer
ordinals determine which record `readBatchAt` selects.

The observer retains each optional integer index alongside its expanded
cell. A null index and a live index that selects a null base cell remain
distinct, including for required fields whose indices must be live. This
follows the [Arrow dictionary encoding layout](https://arrow.apache.org/docs/format/Columnar.html#dictionary-encoded-layout).

`Index.footer_exact` and `Index.block_order` establish the original bounded
footer span and nonoverlapping physical extents. `Index.base_exact`
identifies the dictionary-footer ordinal and original value buffers for a
typed base. `Index.readBatchAt_field` proves absolute buffer spans by schema
position, and `Index.readBatchAt_slot` identifies the original index word
without narrowing. `Index.dictionary_cells_typed` proves that each live
expanded cell has its declared value type. `Index.observe_indexed` and
`Index.observe_failure` connect separate reads with the successful prefix
and the first localized sequential failure.

PyArrow 26.0.1 independently produces and reads
`file-mixed-dictionary-values.arrow` with three batches, both Int32
endpoints, null indices, and live indices selecting null base cells. In the
labeled relocation fixture, the second footer record is physically first,
before either base. Both readers agree on footer order. Synthetic native
controls exercise a short Utf8 dictionary layout, unsupported Int32
declaration width, inconsistent extents and overlaps, limits, and an
out-of-range index in the physically first record. The first footer batch
remains visible and the later batch stays independently selectable.
The [fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS) pin both
the producer output and the relocation.

## Writing

`Dictionary.File.Mixed.Values.Writer.emit` takes fields and record columns
in schema order. It writes the full typed bases in schema order followed by
the caller's ordered records. The writer reuses the mixed-value stream
preflight and column serialization, and the indexed file assembly reserves
the magic bytes, EOS, footer vectors and trailer. Before encoding, it
checks distinct IDs, each supplied base's declared type, index nullability
and wire representability, per-ID bounds, and the shared file budgets.

`Writer.emit_readback` proves recovery of the planned footer descriptors
and extents. `Writer.emit_roundtrip` proves recovery of the schema, typed
bases in emitted order, original optional indices and their expansions by
footer ordinal and in sequence.

PyArrow 26.0.1 reads the 2,762-byte `mixed-dictionary-values-writer.arrow`
and compares all three batches with the independent producer file. The
readback checks each typed base and its bitmap, the exact footer vectors,
both signed Int32 endpoints, a null index, and a live required index
selecting a null cell. The emitted file is pinned at SHA-256
`06c8c6a08bef7173a2584407dce86c0e526ca8b295e616254f829dbce554ff66`.
Native controls exercise a wrong typed base, duplicate IDs, a null index in
a required field, a live index beyond its base, an in-base index above its
wire width, shared limits, and an empty Int32 base with zero records.

## Append-only indexed reading

`Dictionary.File.Mixed.Values.Delta.readIndex` opts into one full typed
base per declared ID followed by zero or more appends to that ID. It
rejects a delta before its base, an undeclared ID, and a second full
update. The shared indexed-delta preflight checks extents, overlaps,
entries, padded dictionary bytes, decoded entries, accumulated copy
work, and width-based record work before decoding dictionary bodies.

Dictionary updates use their schema-declared value layout and are folded
in dictionary-footer order. All records use the resulting dictionaries,
including records physically before a referenced base or delta. Record
selection and sequential observation use record-footer order. The
`Index.final_lookup` and `fold_appends` laws identify per-ID
concatenation, and `Index.final_typed` identifies the declared type of
each accumulated cell. `Index.update_exact` and the shared record index
prove original dictionary buffers and original width-sized record slots.
`Index.dictionary_slot` relates original validity to expanded nulls.
A failed sequential read retains the successful footer prefix, and a
later ordinal can still be read independently.

PyArrow 26.0.1 produces and reads
`file-mixed-dictionary-value-deltas.arrow` with three appends across two
value kinds and four batches. The separately pinned relocation moves intact
frames and reverses two Int32 delta descriptors in the dictionary footer.
The first physical record then uses indices from physically later deltas.
Both readers agree on the changed Int32 lookup and the unchanged UTF-8 lookup.
Native controls include a UTF-8 delta relabeled as Int32 and an invalid
live index in the second footer record. [Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS)

## Append-only indexed writing

`Dictionary.File.Mixed.Values.Delta.Writer.emit` supplies one typed full
base per schema ID, a list of typed appends, and a list of records. The file
places bases in schema order, appends in caller order, and then records in
caller order. Its two footer vectors describe those frames explicitly.
Preflight checks declared types, exact physical layouts and the shared
dictionary and file budgets. Each live record index must fit both its
declared wire width and the final dictionary for its schema ID. A null
index remains separate from a live index selecting a null cell.

`Writer.emit_readback` ties the emitted footer and extents to the public
indexed reader. `Writer.emit_roundtrip` proves exact schema, typed
updates, final dictionaries and original optional indices, with
reference-expanded record batches by footer ordinal and in sequence.

The emitted `mixed-dictionary-value-delta-writer.arrow` has an Int32
append, a UTF-8 append, and a second Int32 append. PyArrow 26.0.1 reads
four batches and checks all footer descriptors and typed layouts. Its
first record selects appended indices under file lookup rules. Native
tests pass that same record before the appends to the typed stream
writer and observe its bounds refusal. Further controls cover a wrong
typed delta, an out-of-range index and a live index that exceeds its
wire width even though its final dictionary contains the cell.
