# Bounded Arrow V5 indexed ZSTD writing with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.emit`
takes the [uncompressed typed file writer input][planner] and the existing
[ZSTD buffer policy](arrow-ipc-typed-zstd-stream-writer.md). Flat fields use
UTF-8 or signed Int32. Dictionary values use either type, with signed or
unsigned 8-, 16-, 32- or 64-bit index layouts. The physical layout is the
opening schema, full bases in schema order, appends in caller order,
records in caller order, modern EOS and the footer. The two footer vectors
retain those independent dictionary and record orders.
[Entry point][defs] · [File reader](arrow-ipc-typed-zstd-file-deltas.md)

Both schema copies advertise `COMPRESSED_BODY`. Batch metadata selects
BUFFER/ZSTD, and only appends set `DictionaryBatch.isDelta`. The assembler
derives exact footer and buffer extents from emitted bytes. Empty descriptors
have length zero, and literal buffers use the signed `-1` prefix. The
uniform-run policy selects a dictionary-free single-segment ZSTD frame
with one RLE block for uniform buffers up to 128 KiB when it saves padded
body bytes. Each selected frame has an explicit content size and a window
equal to its output size. [Shared buffer encoder](arrow-ipc-zstd-buffer-writer.md)

The indexed planner checks typed updates, entries, decoded entries, append
count, resulting-size copy cost and structural work. It binds each record
to the final dictionary for its schema ID, including the last append.
Index representability, index nullability and final per-ID bounds are
checked separately. The assembler accounts for measured padded dictionary
bodies, both schema copies, footer and EOS. Shared ZSTD accounting checks
physical and logical extents, two indexed scans, expanded bytes, window
size and the remaining codec allowances. [Planning][planner] · [Assembly][assembly]

`emit_roundtrip` shows that successful emission recovers both schemas,
the exact footer and its extents, original base and append messages and
buffers, final dictionaries, and typed records in sequence and by
ordinal. It recovers the supplied optional index slots. The public
reader's wire and slot laws connect the original compressed bytes to the
expanded cell and distinguish a null index from a live index selecting
a null dictionary cell. [Writer proofs][thms] · [Reader proofs][reader-thms]

PyArrow 26.0.1 independently verifies the pinned compressed and
uncompressed Lean output. The first record uses a slot in the last
Int32 append and a live reference to a null UTF-8 append cell in a
required field. PyArrow verifies both schema features, the measured
extents, and every logical buffer, including actual RLE in both typed
append layouts and both nonempty record bodies. Native checks cover the
same first record's refusal under stream-local lookup, wrong typed
updates, width and bounds, and exact and one-under admission limits.
[Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Thms
mkdir -p /tmp/typed-zstd-delta-file
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/typed-zstd-delta-file
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_delta_file_writer.py /tmp/typed-zstd-delta-file
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Writer/Defs.lean
[planner]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Delta/Writer/Defs.lean
[assembly]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Compressed/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Writer/Thms.lean
[reader-thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_delta_file_writer.py
