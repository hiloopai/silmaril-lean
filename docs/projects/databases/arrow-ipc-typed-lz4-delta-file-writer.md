# Bounded Arrow V5 indexed LZ4 writing with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.emit`
writes flat little-endian V5 files with BUFFER/LZ4_FRAME bodies. It
accepts plain UTF-8 and signed Int32 fields, UTF-8 and signed Int32
dictionary values, and signed or unsigned 8-, 16-, 32-, and 64-bit
dictionary indices. [Entry point][defs]

The shared typed file planner checks one full base per declared ID and
checks each append's ID and value type. The writer emits the full bases
in schema order, the appends in caller order and the record blocks in
caller order. The dictionary and record footer vectors describe their
respective blocks in those orders. Every record uses the final
dictionary for each schema ID, so even the first record can select a cell
from the last append. Index width, validity and final dictionary bounds
are checked separately. A required index field may still select a null
dictionary cell with a live slot. [Indexed append reader](arrow-ipc-typed-lz4-file-deltas.md)

Both normalized schemas advertise `COMPRESSED_BODY`. Each data message
declares BUFFER/LZ4_FRAME and carries measured aligned descriptors. The
uniform-run policy emits empty descriptors, literal `-1` buffers and a
single independent compressed block under the 64 KiB block descriptor
when a uniform run saves padded bytes. The literal policy emits empty
and literal forms. The typed writer profile has append-only updates and
single-block independent frames. [Stream buffer selection](arrow-ipc-typed-lz4-delta-stream-writer.md) · [Arrow IPC specification](https://arrow.apache.org/docs/format/Columnar.html#ipc-file-format)

The indexed planner and encoder check entry, decoded entry, copy work,
physical dictionary and file bytes, expanded bytes, per-body codec caps
and cumulative work including two indexed buffer scans. Successful
emission carries a certificate from the public indexed reader. The
roundtrip theorem recovers both schemas, footer descriptors and original
spans, typed base and append order, final dictionaries and original
optional index slots. It relates every selected batch to its original
buffers and to the same batch in the complete sequential observation.
The reader's slot law relates each original optional slot to its expanded
value for both null routes. [Writer theorems][thms] · [Reader slot law][reader]

The PyArrow 26.0.1 oracle checks both schema copies, measured footer
extents and every decompressed buffer against the uncompressed reference.
The pinned Lean output has genuine compressed blocks in an Int32 append,
a UTF-8 append and both nonempty record bodies, alongside literal and
empty buffers. PyArrow verifies final dictionaries, original slots and
both null routes, including a live null selection in a required field.
The native tests exercise final-file visibility, type and width
refusals, and exact and one-under budgets. [PyArrow oracle][oracle] · [Native tests][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.Thms
mkdir -p /tmp/typed-lz4-delta-files
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/typed-lz4-delta-files
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_delta_file_writer.py /tmp/typed-lz4-delta-files
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Writer/Thms.lean
[reader]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Thms.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_delta_file_writer.py
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Writer/Tests.lean
