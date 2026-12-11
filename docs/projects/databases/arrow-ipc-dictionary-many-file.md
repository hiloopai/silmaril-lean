# Checked indexed Arrow IPC files with multiple dictionaries

`Dictionary.File.Many.readIndex` opens a bounded, nonempty list of flat Utf8
dictionary fields with distinct signed IDs and signed Int32 indices. Each
declared ID has one full base, which may contain zero entries. The profile
uses modern uncompressed V5 framing, matching embedded and footer schemas,
contiguous checked block extents and exact EOS before the footer. It refuses
dictionary deltas, replacements and base-free files. The
[append-only file profile](arrow-ipc-dictionary-many-delta-file.md) has its
own entry point.

The reader sorts tagged descriptors by physical offset to check alignment,
bounds, coverage and overlap. Both vectors retain their original footer
ordinals. A base can physically follow a record that uses it. The footer's
record vector controls the observed batch order, and the field's schema ID
controls which full base expands its nullable indices. [Pinned Arrow IPC file specification](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format)

Opening checks all dictionary and record headers, charges cumulative
dictionary bytes, entries, record rows and the shared structural and body
work, then decodes the bases. `Index.readBatchAt` decodes only the selected
record body. `Index.observe` reads in footer order and retains the prefix
before the first failed record. Theorems connect the selected record and
each ID's loaded base to their original descriptors and bytes, relate
indexed reads to the sequential prefix, and identify the first failed
record's footer descriptor. [Public theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Many/Thms.lean)

Unknown and duplicate bases report the dictionary footer ordinal and
absolute frame offset. A missing base reports the first missing schema ID.
Record body failures report the selected record offset, with the schema
ID and row for index errors.

## Interoperability

PyArrow 26.0.1 independently produces and reads
`file-many-dictionaries.arrow`. It contains four nonnegative dictionary
IDs with differing lengths, including an empty dictionary, nullable
indices and three record batches, one of which is empty.
`file-many-dictionaries-reordered.arrow` is a labeled mutation that
relocates complete frames so the first physical record precedes all
dictionaries. It independently permutes the dictionary and record footer
vectors and updates their block offsets. PyArrow and Lean read both files
in footer order and agree on every dictionary, index column and typed batch.

The producer and replay can be checked from the repository root with the
pinned PyArrow version.

```sh
python scripts/arrow-ipc-dictionary/fixtures.py
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
```

## Writer

`Dictionary.File.Many.Writer.emit` accepts one supplied full base per
schema field and one index column per field in each record. It emits
the bases in schema order, then the caller's record batches. The footer
descriptors use these frame offsets and lengths, and the header and
footer carry the same schema.

The writer uses the indexed reader's limits, including shared layout
work and padded dictionary body bytes, and checks shape and signed
indices before serialization. Successful output opens through the
public reader with the exact bases and typed records at every ordinal.
The theorem also connects independent lookup to the complete sequential
observation. [Writer theorems](../../../Silmaril/Formats/Arrow/Dictionary/File/Many/Writer/Thms.lean)

The pinned PyArrow oracle reads a 3,330-byte writer fixture with four
nonnegative IDs, an empty dictionary, nullable indices, one required
field and three record batches including an empty batch. It compares
both footer vectors with the emitted frames and checks that the embedded
and footer schemas match.

Run the native suite and independent oracle from the repository root
with the pinned PyArrow and NumPy versions.

```sh
lake build --wfail arrow_ipc_metadata_tests
mkdir -p /tmp/arrow-files
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/arrow-files
python tests/formats/arrow-ipc/read_writer_fixtures.py /tmp/arrow-files --files
```
