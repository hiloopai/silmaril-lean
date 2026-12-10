# Indexed Arrow IPC dictionary files

`Silmaril.Formats.Arrow.Dictionary.File.readIndex` admits modern,
uncompressed, little-endian V5 IPC files declaring one Utf8 dictionary field
with signed Int32 indices. It requires an embedded Schema matching the
footer, exactly one full DictionaryBatch for the declared ID, and modern
EOS immediately before the footer. The opt-in `File.Delta.readIndex` adds
same-ID delta appends. Both profiles require a base and reject replacement.
`File.Delta.readIndexOrSchemaOnly` also admits dictionary files with zero
blocks. The file profiles cover a single dictionary field.
[Reader](../../../Silmaril/Formats/Arrow/Dictionary/File/Defs.lean) ·
[Delta reader](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Defs.lean) ·
[Schema-only reader](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/SchemaOnly/Defs.lean) ·
[Arrow file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format) ·
[Footer IDL](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)

The reader checks the signed footer length, both Block vectors and their
descriptor widths, and a contiguous aligned layout from the embedded
Schema to EOS. Record descriptors are in physical order. The dictionary
may occupy any block position. Before decoding a body, both readers check
every descriptor against its original continuation prefix, padded metadata
length and Message body length. A record slot must contain a RecordBatch.
The first dictionary slot must contain the full batch for the matching signed ID.
With deltas enabled, later dictionary slots must contain deltas for that ID.
The physical layout check uses offsets. The reader applies dictionary updates
in the order of the footer's dictionary vector and uses the final dictionary
for every record ordinal, including records physically before a delta.
[Metadata decoder](../../../Silmaril/Formats/Arrow/Metadata/Defs.lean)

The wire cap and the dictionary stream's byte-tree limits apply before
decoding metadata. Opening also checks the per-message metadata and row
limits, footer record count, and aggregate declared record rows in footer
order. The dictionary entry and body caps apply before the dictionary
column is decoded. The delta reader also bounds the delta descriptor count and
debits the base and every delta in footer order before any dictionary body
decode. It charges the padded body length against `dictionaryBytes`, the
declared row count against `file.entries`, and the dictionary size after each
update against `dictionaryWork`. The per-message body cap and physical column
checks apply when each indexed record is read. The loaded array is reused for
every batch.

`Index.readBatchAt` returns nullable signed indices and their expanded
nullable strings. An absent ordinal returns `.ok none`. A malformed
selected body or index reports its absolute frame offset. Invalid signed
indices also report the zero-based row in that batch. `Index.observe`
reads in footer order and retains the prefix before the first failure.
The prefix length gives the failed record ordinal, including empty
records. Independently selecting that ordinal reproduces the error.
Deltas use the same indexed observation and report dictionary opening failures
with the zero-based ordinal in the dictionary vector and the frame offset.
The delta lookup theorem expands the original nullable Int32 column against
the concatenation of the original base and deltas in footer order.
[Index laws](../../../Silmaril/Formats/Arrow/Dictionary/File/Thms.lean) ·
[Delta laws](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Thms.lean) ·
[Delta axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Axioms.lean)

The schema-only result requires an empty dictionary vector and an empty
record vector. It checks the embedded bodyless Schema against the footer
and requires the original EOS marker to fill the space between them. Its
dictionary and all indexed lookups are absent, and its observation has zero
batches. A missing base with any record descriptor reports the first
record's ordinal and descriptor offset, including for a zero-row record.
[Schema-only laws](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/SchemaOnly/Thms.lean) ·
[Axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/SchemaOnly/Axioms.lean)

PyArrow 26.0.1 produces and independently reads the pinned files by
record ordinal, checking the schema, signed indices and expanded values.
The base file includes null indices, a null dictionary entry, an empty
string, multibyte Utf8, and an empty record batch. The fixtures also cover an
empty dictionary, one delta, and two deltas interleaved with records. Native
controls include reordered delta descriptors, an early record that uses the
last delta, invalid updates and frame extents, and cumulative budget failures
with a malformed base body. The 366-byte schema-only fixture has a 160-byte
Schema metadata span, EOS at byte 176, and a footer at byte 184 with two
explicit zero-length Block vectors. PyArrow reads the declared field with
zero record batches and zero column chunks.
[Fixture hashes](../../../tests/formats/arrow-ipc/file-fixtures.json) ·
[Wheel pins](../../../tests/formats/arrow-ipc/requirements.txt) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/File/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.File.Axioms +Silmaril.Formats.Arrow.Dictionary.File.Delta.Axioms +Silmaril.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.Thms
python3.14 -m venv /tmp/arrow-ipc-venv
/tmp/arrow-ipc-venv/bin/pip install --require-hashes -r tests/formats/arrow-ipc/requirements.txt
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/file_fixture.py --regenerate
```

## Checked single-base writer

`Silmaril.Formats.Arrow.Dictionary.File.Writer.emit` takes one declared
dictionary field, the exact nullable Utf8 dictionary cells in index order,
and the nullable signed Int32 indices for each record. It writes one full
DictionaryBatch followed by the supplied records in order. Field nullability
governs the index bitmap. A present index into a null dictionary entry
expands to null and retains its original signed index in the typed batch.
An empty input record list still writes the supplied dictionary base.
[Writer](../../../Silmaril/Formats/Arrow/Dictionary/File/Writer/Defs.lean)

Before constructing the carrier, the writer checks the signed dictionary ID,
each record's nullability and index bounds, dictionary entries, record count,
per-message rows and aggregate record rows, Utf8 offsets, metadata and body
sizes, and the total file extent. It writes a matching Schema in the Message
and footer, then checks the assembled bytes with `File.readIndex`. It
returns bytes only when the strict reader recovers the planned footer, the
supplied dictionary and all ordered typed batches. The round-trip theorem
also gives each independent indexed lookup and its reference expansion.
[Round-trip law](../../../Silmaril/Formats/Arrow/Dictionary/File/Writer/Thms.lean) ·
[Axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/File/Writer/Axioms.lean)

The pinned PyArrow reader opens the actual emitted files and checks their
schemas, dictionary arrays, signed indices, batch order and expansion. The
fixtures include duplicate dictionary cells, both signed ID endpoints,
null indices and dictionary cells, empty records, an empty dictionary,
and a file with one base and zero records.
[Independent reader and hashes](../../../tests/formats/arrow-ipc/read_writer_fixtures.py) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/File/Writer/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.File.Writer.Axioms +Silmaril.Formats.Arrow.MetadataWriter.Thms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/arrow-files
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/read_writer_fixtures.py --files /tmp/arrow-files
```

## Checked append-only writer

`File.Delta.Writer.emit` takes a declared field, one base, an explicit list
of delta cell lists, and the supplied record indices. It emits the base and
deltas before the records, with the same dictionary ID in every update and
the dictionary footer vector in append order. Every batch, including the
first, can address entries in the final delta. This profile writes one
uncompressed UTF-8 dictionary with signed Int32 indices and append-only
updates. An empty delta list emits the same bytes as the single-base writer
when both profiles admit the input.
[Delta writer](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Writer/Defs.lean)

Before writing bodies, the writer charges each padded dictionary body, the
cumulative entry count, and the sum of dictionary sizes after each update,
using the reader's budget rules. An empty append still charges its body
and the current dictionary size. The output passes the opt-in indexed reader
and matches the planned footer, each update's row count, the concatenated
dictionary, and all typed batches. The round-trip theorem recovers the
original base and each delta in footer order, including empty appends.
[Round-trip law](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Writer/Thms.lean) ·
[Axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Writer/Axioms.lean)

Pinned PyArrow 26.0.1 accepts the three emitted two-delta fixtures. These
cover early lookup into the final delta, null indices and dictionary cells,
empty records, an empty base that grows, and a dictionary that stays empty
through two zero-row deltas. The oracle compares both footer Block vectors
with the emitted messages and checks the base and delta flags.
[Independent reader and hashes](../../../tests/formats/arrow-ipc/read_writer_fixtures.py) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/File/Delta/Writer/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.File.Writer.Axioms +Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/arrow-files
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/read_writer_fixtures.py --files /tmp/arrow-files
```
