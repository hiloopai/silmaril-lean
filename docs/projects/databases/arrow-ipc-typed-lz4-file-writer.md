# Bounded indexed Arrow V5 files with typed LZ4 emission

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.emit`
accepts the existing typed file input and the LZ4 stream writer's buffer
policy. It emits one full typed base per distinct ID in schema order, then
records in caller order. The file has modern EOS before its footer. The
footer's dictionary and record vectors retain the original physical
offsets, metadata extents including the envelope and padded body lengths.
[Writer][defs] · [Indexed reader](arrow-ipc-typed-lz4-file.md)

The opening message and footer use the same Schema payload and advertise
the singleton `COMPRESSED_BODY` feature. Ordinary and nested RecordBatch
tables select BUFFER/LZ4_FRAME and contain the measured physical descriptors.
Node lengths and null counts describe the logical columns. Zero-length
buffers use empty descriptors. Other buffers use literal sentinels or
one independent compressed block for a uniform run of at most 64 KiB
when the padded representation saves bytes. The literal policy uses empty
descriptors and sentinels. [Arrow V5 file format][arrow] ·
[Stream policy](arrow-ipc-typed-lz4-stream-writer.md)

The typed shape pass checks the dictionary value types, signed UTF-8
offsets and per-field nullability, row counts and bounds. The writer
checks index representability separately from per-ID lookup. It reserves
schema, layout, binding and frame work with the indexed reader's formulas.
Each compressed body charges its padded physical extent, logical expansion
and two scans of the metadata, physical body and descriptor list, as in
the reader. Full bases also debit the physical dictionary body cap.
Measured extents and remaining limits are checked before encoding each
body. The writer charges the opening schema, footer and both magic
markers in the total wire bound.

`emit_readback` relates the public index to the exact assembled schema,
footer and extents and the caller's typed bases. `emit_roundtrip` relates
every footer ordinal to the sequential observation and reference-expanded
batch, retains original optional indices, and supplies each record's
original-file wire witness. The indexed reader's base, field and buffer
theorems identify original slices under those same footer descriptors.
A null index and a live index into a null base cell have distinct slots,
including when the schema requires the index to be live. [Theorems][thms]

PyArrow 26.0.1 independently reads the pinned Lean-emitted compressed and
uncompressed files. The oracle compares both schema copies, exact footer
extents, logical buffers and typed batches. A UTF-8 dictionary data buffer
and an Int32 record data buffer each contain a genuine compressed block.
The fixture includes a second, empty batch, signed and unsigned indices,
UTF-8 strings, Int32 endpoints and both null routes. Native tests check the
exact and one-under wire, physical, expansion, double-scan work and
dictionary byte limits. [Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/typed-lz4-file-writer
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_file_writer.py /tmp/typed-lz4-file-writer
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_file_writer.py
[arrow]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/docs/source/format/Columnar.rst#ipc-file-format
