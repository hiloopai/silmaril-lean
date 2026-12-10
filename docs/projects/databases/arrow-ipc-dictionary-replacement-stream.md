# Checked Arrow IPC dictionary replacement

`Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.read` opts into
replacement and delta append for the single Utf8 dictionary with signed Int32
indices in modern, uncompressed, little-endian V5 IPC. The Schema can carry
an empty feature vector or the singleton `DICTIONARY_REPLACEMENT` feature.
The reader also accepts the absent vector emitted by the pinned PyArrow
producer. The strict and delta-only readers retain their own admission and
refusal rules.
[Reader](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Defs.lean) ·
[Arrow Schema IDL](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs)

In the Arrow stream format, a non-delta DictionaryBatch replaces an existing
dictionary with the same ID, and delta batches append for future records.
The file format permits one non-delta batch per ID and applies deltas in
footer order. This entry point reads the stream carrier. Existing file
readers and writers retain their own profiles.
[Arrow stream and file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#deviations-from-the-ipc-streaming-format) ·
[DictionaryBatch semantics](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L122-L137)

The first full dictionary is generation 0. Every later full dictionary
replaces it and advances the generation. A delta appends to the active
generation without advancing it. All records and deltas require an admitted
base. Every dictionary message must carry the declared ID and decode as a
single checked Utf8 column. Each record event retains its generation,
nullable indices, and expanded values. An index into a slot discarded by a
replacement is invalid until that slot exists in the active dictionary.

The base, replacements, and deltas debit the same decode and work budgets
before their bodies are decoded. The active-entry cap applies to the new
dictionary length. The decoded-entry cap sums entries from every full and
delta body, including entries discarded later. The work cap charges the
base length, then the old array length plus the incoming entry count for
each update, allowing for copying or releasing the old array. The wire cap
bounds serialized bytes including Utf8 data. A shared update count includes
empty updates. Record count and row budgets remain cumulative across all
generations.

Schema-only EOS is valid. A complete stream ends with the modern eight-byte
EOS marker at the carrier length. A failed trace retains only completed
messages, including the base and any earlier updates. The failed ordinal
counts completed frames after Schema, and the byte offset identifies the
start of the first refused frame or marker.

`generation_lookup` determines a record's generation and reference lookup
from only the earlier events. `read_wire` ties the ordered prefix, dictionary
bodies, indices, and terminal position to the original carrier.
`TraceWire.summary` establishes the reference interpretation, failure
ordinal, and cumulative decoded-entry and work bounds.
[Theorems](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Thms.lean)

PyArrow **26.0.1** writes and independently reads the pinned stream with two
replacements and an intervening delta. The same valid index observes
different values in different generations. The oracle also checks that
PyArrow's file writer refuses replacement. The feature-flag case is a
labeled Schema mutation. Native tests exercise invalid IDs, layout and
late indices, exact EOS, budget precedence, and refusal by both prior
dictionary readers.
[Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Axioms +Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Axioms +Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Thms
python3.14 -m venv /tmp/arrow-ipc-venv
/tmp/arrow-ipc-venv/bin/pip install --require-hashes -r tests/formats/arrow-ipc/requirements.txt
/tmp/arrow-ipc-venv/bin/python -I scripts/arrow-ipc-dictionary/fixtures.py
```

## Checked replacement writer

`Dictionary.Stream.Replacement.Writer.emit` writes the supplied base and
explicit record, replacement and append steps in order. A full replacement
uses `isDelta = false` and starts the next generation. A record can address
only the active dictionary at its frame. The writer advertises
`DICTIONARY_REPLACEMENT` when the steps contain a replacement. Append-only
inputs retain the original stream encoding.
[Writer](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Writer/Defs.lean)

The writer checks wire and frame sizes, active entries, cumulative decoded
entries and dictionary work before encoding. An empty replacement still
charges the outgoing dictionary size. The checked public reader certifies
the output. `emit_roundtrip` gives the exact typed events and `emit_prefix`
proves that a successful extension preserves earlier events and batches.
The native controls also check the file reader's refusal of a full update
in a delta slot.
[Round-trip and prefix laws](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Writer/Thms.lean) ·
[Axiom audit](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Writer/Axioms.lean)

Pinned PyArrow 26.0.1 reads the emitted stream with a shrinking replacement,
an append and an empty replacement. The oracle retains the earlier batches
through EOS and checks each original dictionary and its typed values. A
deterministic mutation places an index from the base in the first record
after the shrinking replacement. PyArrow's full batch validation rejects
that index, and the saved earlier batch retains its original values.
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Replacement/Writer/Tests.lean) ·
[Independent reader and hashes](../../../tests/formats/arrow-ipc/read_writer_fixtures.py)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Axioms +Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-streams
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/read_writer_fixtures.py --streams /tmp/arrow-streams
```
