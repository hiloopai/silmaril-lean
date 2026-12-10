# Bounded indexed Arrow V5 files with typed ZSTD dictionaries

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.readIndex`
opens little-endian V5 files with flat plain UTF-8 or signed Int32
fields and UTF-8 or signed Int32 dictionary values. It accepts signed
and unsigned 8-, 16-, 32- and 64-bit indices. Each distinct schema ID
has one full base. `Index.readBatchAt` selects a record-footer ordinal
and `Index.observe` traverses the footer in order until the first
refusal. A malformed record payload can leave later records directly
readable. Dictionary updates are outside this profile.
[Entry point][defs] · [Shared indexed traversal][shared]

The file reader checks the original footer descriptors, opening schema,
block extents, overlap and EOS. It checks physical extents in address
order, loads dictionaries in dictionary-footer order, and selects
records in record-footer order. Both normalized Schema copies must
agree on the ordered typed fields and the compression feature. An
absent or empty features vector normalizes to false and a singleton
`COMPRESSED_BODY` normalizes to true. PyArrow 26.0.1 omits the feature
from both copies in the pinned file. Every dictionary and record body
must select BUFFER/ZSTD in its batch metadata. The checks reflect Arrow's
separate schema-feature and per-batch codec fields.
[Arrow file and stream formats][ipc] · [Arrow Message][message] · [Arrow Schema][schema]

A zero-length buffer consumes no prefix. A nonempty buffer starts with
a signed little-endian length word. The `-1` sentinel selects the
following literal bytes. A nonnegative word selects exactly one
dictionary-free standard Zstd frame with the declared output length.
The shared stream decoder accepts raw, RLE and compressed blocks and
checks an optional checksum, the exact payload extent and the existing
strict `distance < Window_Size` rule. It rejects skippable frames,
external dictionaries and trailing frames or bytes. The caps can
exclude otherwise valid producer frames.
[Typed ZSTD stream](arrow-ipc-typed-zstd-stream.md) · [Checked frame](../formats/zstd-huffman-frame.md)

Opening checks file and IPC caps, dictionary entries and physical bytes,
and the record row and structural work budgets. Before materializing any
base it reserves physical and expanded bytes, codec rows and cells,
compressed payload bytes, block headers, retained history work and
entropy capacity across the dictionary and record vectors. Each admitted
record retains its own allowance. Structural work covers both body
scans, plus the expanded bytes. The codec scans each planned frame at
opening and again when the chosen body is decoded. Its block-header
count bounds each pass. A resource refusal aborts index construction.
A malformed record descriptor prefix is kept at its footer ordinal and
a malformed compressed payload is reported on read.
[Stream accounting](arrow-ipc-zstd-stream.md)

The proof interface relates the parsed footer and schema to their
original slices. A checked block fixes the metadata and padded body
extent. `BodyWire.buffer_at` identifies the original descriptor span and
expanded bytes. The base and slot theorems connect those buffers to a
typed column and its schema ID. A null index keeps its absent original
slot. A live index selecting a null base cell keeps its integer slot,
including in a required field. Indexed reads match the sequential
prefix and return the same refusal at its first failing ordinal.
[Proof interface][thms]

The pinned PyArrow producer emits type-2 Zstd blocks in dictionary and
record bodies. It independently reproduces the existing uncompressed
file pin. The oracle compares all logical buffers, original index
arrays, typed dictionaries and three record batches against that
reference. Labeled controls relocate a record before the bases,
permute two record-footer entries and substitute a literal base bitmap.
Native tests cover matching and mismatched feature flags, exact and
one-under aggregate caps, and a malformed second record with a
successful direct read of the third.
[Native tests][tests] · [Producer and hashes][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_file.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Defs.lean
[shared]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Compressed/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_file.py
[ipc]: https://arrow.apache.org/docs/format/Columnar.html#ipc-file-format
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
