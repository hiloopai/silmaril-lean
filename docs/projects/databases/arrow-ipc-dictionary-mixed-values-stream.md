# Arrow IPC V5 mixed dictionary values

`Dictionary.Stream.Mixed.Values.read` reads little-endian, uncompressed V5
streams with one full base per distinct dictionary ID, followed by ordered
records and exact EOS. A flat schema can combine Utf8 and signed Int32
dictionary values and can include plain Utf8 and signed Int32 fields. Dictionary
indices use their declared signed or unsigned 8-, 16-, 32-, or 64-bit slots. An
omitted index type defaults to signed Int32. The reader refuses other value
types, nested fields, compression, deltas and replacement.

The schema ID selects the base layout. Utf8 uses validity, offsets and data,
while Int32 uses validity and little-endian signed values. Record indices always
use validity and width-sized data. Bases may arrive in either order. The reader
retains their arrival order and uses schema order for record columns. The
existing wire, metadata, body, field, entry, row, frame and work limits apply
across the stream.

The [Arrow dictionary layout](https://arrow.apache.org/docs/format/Columnar.html#dictionary-encoded-layout)
allows null dictionary cells and defines the dictionary array's null count
from its index validity. Field requiredness therefore constrains the index.
A null index and a live index selecting a null cell both expand to null. The
observation keeps the original optional integer alongside the expanded cell
so the two cases remain distinguishable. In PyArrow 26.0.1, the pinned numeric
column reports one null index in `null_count` and two nulls in `is_null()`.
A required Utf8 dictionary column in the same batch has zero null indices and
two selections of a null base cell.

`read_wire` relates the completed prefix to the original schema, bases and
record frames. `TraceWire.base_uses_schema` identifies each base's checked
body and buffers. `ColumnsWire.field_at` selects a record column's original
buffer span in schema order. Its dictionary clause combines the width-aware
index slot law with reference expansion against the exact tagged base found
by ID. `TraceWire.dictionary_cells_typed` establishes the declared type of
every live expansion. `Internal.decode_first_field_failure` certifies the
preceding field decodes in the failed record. The trace retains the completed
batches and reports the failed frame's absolute offset and post-schema ordinal.

`mixed-dictionary-values.arrows` is independently emitted and read by
PyArrow 26.0.1. It covers both signed Int32 endpoints, a numeric null dictionary
cell, a null index, required indices selecting a null Utf8 cell, and two
interleaved batches. The synthetic controls shorten a Utf8 buffer vector to a
fixed-width layout and make a live numeric index out of range in the second
record. The native suite also relocates the complete base frames and routes
a complete Utf8 base to the Int32 ID to test schema-directed dispatch.
The fixture and its generation command are recorded with the
[other dictionary fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS).

## Shared Arrow Events

`Dictionary.Stream.Mixed.Values.Events` projects the completed records of
strict, append-only and replacement readers into the shared
`Arrow.Events.EventStream`. The LZ4 and ZSTD update readers use the same
compressed append and replacement adapters. Each logical schema position
keeps its name and expanded UTF-8 or Int32 kind. Cells reuse the original
tagged values. Dictionary updates affect record expansion in the physical
reader and contribute no logical record batches.

The adapter reads the expanded columns already stored in each record. A
null index and a live index selecting a null dictionary cell both yield
`none` in the shared table, including live selections in required index
fields. Index nullability, original optional slots, IDs, base and update
values, generation tags and wire spans remain available on the physical
observation side. An opening error has no logical schema. After opening,
an IPC error keeps its physical frame ordinal, absolute byte offset and
cause along with all completed rows. Successful EOS becomes the shared
`.eos` outcome, whose type carries no byte offset.

`ofRead_collect` proves exact ordered collection of expanded rows and the
original outcome. The reader alignment laws discharge its shape premise
for uncompressed, LZ4 and ZSTD streams across all three lifecycle profiles.
The adapter refuses a manually constructed misaligned batch at its record
ordinal and retains the preceding logical batches. The native regression
reuses the schema-feature-labeled PyArrow replacement stream and verifies
ordered rows through replacements and an append, both null routes, a
stale-index error, and an EOS budget refusal after all five records.
[Adapter](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Events/Defs.lean) ·
[Collection laws](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Events/Thms.lean)

## Writing

`Dictionary.Stream.Mixed.Values.Writer.emit` takes schema-ordered flat fields
and record columns, a typed base paired with each dictionary field, and a
permutation of the declared IDs for base frame order. It checks the declared
value type against the supplied base, then charges schema, entries, buffers,
records, rows, wire bytes, and work before emitting. Index preflight checks
wire representability and bounds against that field's base. Required fields
require a live index. Their bases can contain null cells.

The writer shares the integer-index packing and flat column serializers. The
numeric base uses a validity bitmap and signed Int32 payload. The UTF-8 base
uses validity, signed offsets, and string bytes. Column counts, row counts,
nullability, UTF-8 offset range, and each frame's extents are checked before
packing. `Writer.emit_roundtrip` proves exact public-reader recovery of the
schema, ordered typed bases, every original optional index and its reference
expansion, and EOS.

PyArrow 26.0.1 independently reads the 1,776-byte
`mixed-dictionary-values-writer.arrows` stream and compares it to the producer
fixture above. The check pins SHA-256
`c3d602a971b5a9d8920737f3a7ffae4d04897b1340de3ac5274ef885d18f7d9c`
and verifies the reversed base order, base buffer counts and validity bitmaps,
both Int32 endpoints, and the distinction between a null index and a selected
null cell. The native suite covers a base of the wrong type, duplicate IDs,
an invalid base order, a null index in a required field, an in-base index that
does not fit its wire width, shared limits, and an empty Int32 base.

## Append-only reads

`Dictionary.Stream.Mixed.Values.Delta.read` uses the same schema and typed
body decoders with the many-ID append-only stream lifecycle. The reader
requires one full base per declared ID before updates or records. A delta
uses the value layout of its active ID and appends only to that dictionary.
A full update after initialization is refused as replacement.

The complete wire-byte cap covers schema, bases, deltas, records, and EOS.
Entry, row, frame, and work budgets are cumulative. Before decoding a delta,
the reader reserves copy work for its named base and work to rebuild the
typed bindings. Records between appends reuse the active bindings. Each
record checks its original indices against the dictionaries at its frame.

`Delta.read_wire` proves contiguous original frames through the first
refusal. `TraceWire.record_at` identifies the record's original buffers and
reference expansion after just its preceding events.
`TraceWire.record_preserved` shows that the same original slots and
observed values still agree after later appends. `append_slot` preserves
every existing slot, `append_other` preserves every other ID, and
`null_routes` relates the two different index observations to their
common expanded null value.

The genuine PyArrow 26.0.1 producer writes
`mixed-dictionary-value-deltas.arrows` with separate Int32 and Utf8 appends
at different record boundaries. It independently reads three record
snapshots and verifies their retained dictionaries after EOS. Synthetic
controls include a future UTF-8 index, a delta before its base, a malformed
delta buffer vector, and metadata mutations for an undeclared ID and
replacement. The [fixture hash](../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
pins the producer output.

### Append-only typed writing

`Dictionary.Stream.Mixed.Values.Delta.Writer.emit` takes schema-ordered
typed full bases, their ID permutation, and caller-ordered append and
record steps. Each append supplies its ID and typed cells. Before packing
frames, the writer checks the declared value layout, the shared entry and
wire limits, copy and binding work, and delta count. Record preflight
checks shape, nullability, index representability, and bounds in the
dictionary at that frame. A required index can select a null base cell.

`emit_roundtrip` recovers the schema, typed bases in their emitted order,
exact appends, and original optional slots through the public delta reader.
The original-frame witness relates typed batches to the dictionaries
available at each frame. `emit_prefix` proves that extending a successful
stream with further steps preserves every earlier observation when the
extension also succeeds.

The writer fixture emits permuted full bases and separate Int32 and Utf8
appends across three batches. PyArrow 26.0.1 re-reads the exact base and
delta layouts and compares each batch and its retained dictionary snapshot
with the independent producer fixture. Native controls refuse a future
index, a wrong typed delta, and overruns of the shared limits.

## Replacement generations

`Dictionary.Stream.Mixed.Values.Replacement.read` admits one full typed
base per schema ID, then interleaved records, appends and full replacements.
An append keeps the generation number. A replacement starts the next
generation of the named ID and can shrink or empty its dictionary. Each
record retains its optional indices and the active generation tags in
dictionary schema order. Its live indices address only the dictionary in
that generation. A required index can select a null dictionary cell.

The replacement profile accepts an absent or empty Schema feature vector,
or the singleton `DICTIONARY_REPLACEMENT` value. Following the many-ID
replacement profile, a full post-base update requires that feature. The
Arrow Schema definition uses value 1 to signal multiple full dictionaries
with the same ID. [Arrow V5 feature definitions](https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs#L66-L80) · [Many-ID replacement policy](arrow-ipc-dictionary-many-replacement-stream.md)

The input wire limit covers all generations. Replacing a dictionary
credits only its retired active entries. The cumulative decode budget
never receives that credit. Both updates debit the old and incoming slots
and the cost of binding the resulting active dictionaries. The shared
update cap spans IDs, while the generation cap applies to each ID.

`read_wire`, `TraceWire.update_at`, and `TraceWire.dictionary_at` link
the completed prefix to the original frames, generation tags, layouts,
validity bits and full-width slots. `replace_other` proves isolation by
ID. `TraceWire.dictionary_stable` proves that the same earlier frames
and indices retain their typed dictionary observations under later
updates. The trace retains completed batches through the first refusal.

PyArrow 26.0.1 produces shrinking Int32 and UTF-8 replacements at separate
record boundaries, an Int32 append, and an empty Int32 replacement across
five batches. The genuine producer omits the feature and the checked
reader refuses its first replacement. The separately pinned Schema-only
edit supplies the feature and preserves the complete post-Schema byte
sequence. PyArrow independently replays both and verifies earlier
dictionary snapshots after EOS. Native controls cover a retired UInt8
index and a UTF-8 replacement frame relabeled under an Int32 ID.
[Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS)

### Writing replacement generations

`Dictionary.Stream.Mixed.Values.Replacement.Writer.emit` accepts the
schema and full typed bases, a permutation of base IDs, and caller-ordered
record, append and replacement steps. It advertises the singleton
`DICTIONARY_REPLACEMENT` feature when the steps include a full replacement.
Base-only and append-only inputs use the ordinary featureless Schema.

The writer preflights all steps and the feature's wire allowance before
packing frames. It checks declared types, per-generation live index
bounds, wire representability, required indices, and the shared entry,
decode, work, row and wire budgets. A replacement may shrink or empty
its dictionary. Appends retain the active generation.

`emit_roundtrip` proves exact public-reader recovery of the advertised
feature, schema, ordered bases and updates, original optional indices,
and active-generation record expansions through EOS. `emit_prefix`
preserves earlier observations for successful extensions, including
extensions that add the Schema feature.

PyArrow 26.0.1 reads the emitted fixture with shrinking Int32 and UTF-8
replacements, an Int32 append and an empty replacement across five
batches. It checks each batch's snapshot after EOS. Native controls
refuse a retired index and a wrong typed replacement. An append-only
case produces the same bytes as the existing typed append writer.
