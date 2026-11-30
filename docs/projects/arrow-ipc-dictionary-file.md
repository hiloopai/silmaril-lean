# Indexed Arrow IPC dictionary files

`Silmaril.Formats.Arrow.Dictionary.File.readIndex` admits modern,
uncompressed, little-endian V5 IPC files declaring one Utf8 dictionary field
with signed Int32 indices. It requires an embedded Schema matching the
footer, exactly one full DictionaryBatch for the declared ID, and modern
EOS immediately before the footer. Files with deltas, multiple dictionaries,
replacement, and schema-only files without a base are outside this profile.
[Reader](../../Silmaril/Formats/Arrow/Dictionary/File/Defs.lean) ·
[Arrow file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format) ·
[Footer IDL](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)

The reader checks the signed footer length, both Block vectors and their
descriptor widths, and a contiguous aligned layout from the embedded
Schema to EOS. Record descriptors are in physical order. The dictionary
may occupy any block position. Before decoding a body, the reader checks
every descriptor against its original continuation prefix, padded metadata
length and Message body length. A record slot must contain a RecordBatch.
The dictionary slot must contain the full batch for the matching signed ID.
[Metadata decoder](../../Silmaril/Formats/Arrow/Metadata/Defs.lean)

The wire cap and the dictionary stream's byte-tree limits apply before
decoding metadata. Opening also checks the per-message metadata and row
limits, footer record count, and aggregate declared record rows in footer
order. The dictionary entry and body caps apply before the dictionary
column is decoded. The body cap and physical column checks apply when
each indexed record is read. The loaded array is reused for every batch.

`Index.readBatchAt` returns nullable signed indices and their expanded
nullable strings. An absent ordinal returns `.ok none`. A malformed
selected body or index reports its absolute frame offset. Invalid signed
indices also report the zero-based row in that batch. `Index.observe`
reads in footer order and retains the prefix before the first failure.
The prefix length gives the failed record ordinal, including empty
records. Independently selecting that ordinal reproduces the error.
[Index laws](../../Silmaril/Formats/Arrow/Dictionary/File/Thms.lean) ·
[Axiom audit](../../Silmaril/Formats/Arrow/Dictionary/File/Axioms.lean)

PyArrow 26.0.1 produces and independently reads the pinned files by
record ordinal, checking the schema, signed indices and expanded values.
The base file includes null indices, a null dictionary entry, an empty
string, multibyte Utf8, and an empty record batch. A second file covers an
empty dictionary and a third is a valid file with a delta that this reader
refuses. Native controls mutate descriptors, extents, message kinds,
indices, counts and budget boundaries.
[Fixture hashes](../../tests/formats/arrow-ipc/file-fixtures.json) ·
[Wheel pins](../../tests/formats/arrow-ipc/requirements.txt) ·
[Native tests](../../Silmaril/Formats/Arrow/Dictionary/File/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.File.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Thms
python3.14 -m venv /tmp/arrow-ipc-venv
/tmp/arrow-ipc-venv/bin/pip install --require-hashes -r tests/formats/arrow-ipc/requirements.txt
/tmp/arrow-ipc-venv/bin/python -I tests/formats/arrow-ipc/file_fixture.py --regenerate
```
