# Feather whole-file relations

`Silmaril.Formats.Feather.V2` defines a Feather-local relation from a checked
`KBytes` carrier to an abstract ordered table. `WholeWire` retains the footer
span and parsed footer, the embedded Schema message, the modern EOS marker,
the contiguous ordered footer blocks, each block's metadata and body bytes,
and the `BatchWire` observation for every batch. A relation therefore requires
all referenced bodies and all ordered observations. It does not use a selected
column, a footer-only admission, or a high-level reader result as the validity
judgment.

`AbstractTable` retains record-batch cuts. `FlatTable` is the default consumer
view with those cuts forgotten, and `flattenRel` gives the explicit existential
forgetful arrow from a valid batch-carrier table to its flattened rows. The
flattened view retains schema, nulls, order, multiplicity, and row count.

The exact EOS rule is the modern eight-byte EOS envelope immediately before the
footer. `BlocksFit` requires every indexed block to start at the previous
cursor, remain aligned, and end before that EOS. Configured metadata, body,
field, batch, row, and cell limits are part of the checked implementation
profile. The aggregate `Body.checkBudget` bound is an implementation guard on
materialization. It remains separate from the structural wire relation unless a
future fixed-limits theorem explicitly makes the two equivalent.

The first profile is the uncompressed flat signed Int32/Utf8 subset already
covered by the checked Arrow IPC V5 layers. It admits explicit nulls, empty
batches, and the file's aggregate row and cell budgets. `Body.BatchWire` keeps
validity bitmaps, offsets, payload extents, UTF-8 validity, and ordered row
transpose in the witness.

The normative pins are Arrow Columnar 1.5 and IPC V5 at commit
[`9e5d6978e9acf372cc989aaaf94e863fe8582c90`](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90),
the IPC file section in
[`Columnar.rst`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format),
and the FlatBuffers schemas
[`File.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
and
[`Schema.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs).
The Arrow IPC container requirements are the source of the V2 wire judgment.
PyArrow's convenience writer and reader behavior remain separate producer and
implementation evidence.

The existing pinned uncompressed PyArrow IPC file fixtures provide the first
independent byte evidence. Their hashes and regeneration contract are recorded
in [`file-fixtures.json`](../../tests/formats/arrow-ipc/file-fixtures.json) and
[`file_fixture.py`](../../tests/formats/arrow-ipc/file_fixture.py). A dedicated
PyArrow `feather.write_feather` fixture is tracked at
[`flat-uncompressed.feather`](../../tests/formats/feather-v2/flat-uncompressed.feather)
with its exact hash in [`manifest.json`](../../tests/formats/feather-v2/manifest.json)
and an independent generator and reader check in
[`scripts/feather-v2-oracle/check.py`](../../scripts/feather-v2-oracle/check.py).
The Lean guards run the pinned bytes through `FileReader.readRows` and mutate a
referenced UTF-8 payload byte at offset 448. The mutated file is rejected.
The current Lean profile does not claim nested layouts,
dictionary blocks, legacy framing, BUFFER/LZ4_FRAME, or BUFFER/ZSTD.

V2 compression and dictionary profiles remain separate policy points. Existing
Arrow modules already expose exact LZ4_FRAME and ZSTD buffer relations and
dictionary file relations. Their Feather composition must retain codec use per
file and reject a corrupted referenced payload or footer before adding a
positive relation. Broad codec allowlists and native reader acceptance are not
valid completeness evidence.

Feather V1 is represented by the distinct
[`Silmaril.Formats.Feather.V1.Defs`](../../Silmaril/Formats/Feather/V1/Defs.lean)
dialect and an explicit evidence record for its legacy IDL, reference revision,
and fixture hash. The current structural slice exposes a bounded `FEA1`
framing judgment with a checked metadata span, positive metadata length,
disjoint length trailer, and exact metadata bytes. It also records the legacy
`CTable`, `Column`, and `PrimitiveArray` AST. It does not relate that AST to
the metadata bytes and does not establish table validity. Arrow 0.16.0's
legacy FEA1 writer emits CTable metadata version 2. That metadata version is
separate from the IPC Feather V2 container. Source-bound FlatBuffers decoding,
one null-free PLAIN INT32 profile, a pinned V1 fixture, and typed negative
controls remain open. The IDL and reference reader are pinned to Apache
Arrow 0.16.0 commit
[`05b0e4d30b8d6d09b071d7393d1c592573eabc6b`](https://github.com/apache/arrow/tree/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc)
with the legacy schema in
[`feather.fbs`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.fbs)
and the reader and writer behavior in
[`feather.cc`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.cc).
V1 is not inferred from V2 and is not silently treated as an unsupported V2
file.

[V2 definitions](../../Silmaril/Formats/Feather/V2/Defs.lean) ·
[V2 laws](../../Silmaril/Formats/Feather/V2/Thms.lean) ·
[V2 guards](../../Silmaril/Formats/Feather/V2/Examples.lean) ·
[V2 native fixture check](../../tools/feather-v2/Regression.lean) ·
[Arrow IPC file reader](../../Silmaril/Formats/Arrow/FileReader/Defs.lean) ·
[Arrow body wire relation](../../Silmaril/Formats/Arrow/Body/Defs.lean)
