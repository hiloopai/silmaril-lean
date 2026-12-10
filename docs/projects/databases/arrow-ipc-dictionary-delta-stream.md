# Checked Arrow IPC dictionary delta append

`Silmaril.Formats.Arrow.Dictionary.Stream.Delta.read` opts into delta append
for the [single-dictionary IPC stream](arrow-ipc-dictionary-stream.md).
The Schema still declares one Utf8 field with signed Int32 indices in modern,
uncompressed, little-endian V5 IPC. The strict `Dictionary.Stream.read`
continues to refuse delta messages.

The trace gives the optional base and the ordered append and record events.
Every record uses the dictionary at its own frame, retaining both nullable
indices and expanded strings. A delta must follow an admitted base and carry
the declared ID. Its nested RecordBatch must validate as the same single Utf8
column, with checked field nodes, buffers, validity, offsets and string bytes.
The append extends the array at its end. Indexed null entries and null indices
continue to expand to null. A loaded empty base can receive an append, and
an empty append consumes an ordinal. A later non-delta DictionaryBatch
for the same ID is a typed replacement refusal. The [replacement-capable
reader](arrow-ipc-dictionary-replacement-stream.md) has its own entry point.
[Reader](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Defs.lean) ·
[Arrow Message IDL](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs)

The stream cap covers the whole carrier. The entry cap applies to the base
plus every admitted delta. Before decoding a dictionary body or allocating
its entries, the reader checks that cap and the remaining dictionary slot
budget. The base charges its entry count. Each delta charges the current
array length plus the declared new entries, accounting for a possible copy
of the old array on append. Utf8 byte work is also bounded by the wire cap.
A separate delta count bounds updates, including empty ones. Record count
and row budgets are shared across the stream and debited only by records.

An opening failure is an `OpenError`. After Schema, the first refusal
retains only completed events. Its byte offset is the start of the failed
frame or marker. Its ordinal counts the base, every completed delta, and
every completed record, including empty ones. Exact EOS ends at the carrier
length. Schema-only EOS is also valid.

`referenceExpand_append` proves that later appends preserve earlier
successful lookups. `appendExpansion_reference` equates array append and
lookup with list-based expansion. `read_wire` certifies the contiguous
completed prefix and its next terminal position. `TraceWire.summary`
relates each record to its reference dictionary at that point and proves
the failure ordinal, cumulative entry bound and work bound.
[Theorem headers](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Thms.lean)

The pinned PyArrow **26.0.1** stream emits two mid-stream deltas and reads
back five records, including an empty record and indices that select old,
new and null entries. With `emit_dictionary_deltas=True`, PyArrow emits a
replacement for the tested empty-to-nonempty transition and omits a
dictionary message when the dictionary is unchanged. The native tests use
labeled wire mutations for append to an empty base and an empty append, and
cover wrong IDs, invalid layout and strings, budget precedence, failed
ordinals, and the strict and ordinary readers.
[Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Thms
python3.14 -m venv /tmp/arrow-ipc-venv
/tmp/arrow-ipc-venv/bin/pip install --require-hashes -r tests/formats/arrow-ipc/requirements.txt
/tmp/arrow-ipc-venv/bin/python -I scripts/arrow-ipc-dictionary/fixtures.py
```

## Checked stream writer

`Dictionary.Stream.Delta.Writer.emit` accepts one declared field, an
initial dictionary, and explicit record or append steps. It writes those
steps in the supplied order after the base. A record's signed Int32
indices address only its current dictionary. The writer rejects a record
that uses an entry before the supplying append. Before encoding, it checks
wire bytes, metadata and body sizes, dictionary entries and append work,
and the separate delta, record and row caps.
[Writer](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Writer/Defs.lean)

`emit_roundtrip` recovers the exact declaration, initial dictionary and
ordered events through the public append-only reader, including the
nullable expansion for each record and the final EOS. For two successful
writes that share a base and steps, `emit_prefix` proves that extending the
steps preserves every earlier event and batch. The strict reader opens a
base-only output and reports its usual refusal at the first delta in an
interleaved output.
[Round-trip and prefix laws](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Writer/Thms.lean) ·
[Axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Writer/Axioms.lean)

Pinned PyArrow 26.0.1 reads the emitted interleaved streams, including an
empty base followed by an empty append and then a nonempty append. The
oracle checks message order and flags, then retains the earlier batches
through EOS to check their original dictionaries, indices and values.
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Delta/Writer/Tests.lean) ·
[Independent reader and hashes](../../../tests/formats/arrow-ipc/read_writer_fixtures.py)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Axioms +Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-streams
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/read_writer_fixtures.py --streams /tmp/arrow-streams
```
