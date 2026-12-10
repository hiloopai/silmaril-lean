# Bounded Arrow V5 typed ZSTD stream writing with dictionary replacements

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.emit`
writes flat little-endian V5 streams with one full UTF-8 or signed Int32
base per ID. It accepts the same plain fields and signed or unsigned
8-, 16-, 32-, or 64-bit dictionary indices as the typed replacement reader.
The caller chooses base order and the sequence of appends, replacements
and records. [Entry point][defs] · [Reader profile](arrow-ipc-typed-zstd-replacements.md)

The writer uses the typed replacement planner to validate each update's ID
and declared layout. It checks index width, nullability and bounds
against the dictionary active at the record, including after a shrink.
A full update advances only its own ID's generation. An append preserves
the generation. The planner checks active entry capacity, cumulative
decoded entries, copy and binding work, and update and record counts
before body encoding. Only retired active entries return capacity.

The Schema always advertises both `DICTIONARY_REPLACEMENT` and
`COMPRESSED_BODY`. The codec pass measures aligned BUFFER/ZSTD descriptors
and checks physical and expanded bytes, cumulative work and the existing
codec caps. The uniform-run policy selects empty descriptors, literal
`-1` buffers or one dictionary-free ZSTD RLE block for a bounded uniform
run when it saves padded bytes. The literal policy selects empty and
literal buffers. [ZSTD buffer encoder](arrow-ipc-zstd-buffer-writer.md)

Successful emission carries exact public-reader readback through modern
EOS. The proof recovers the schema, base order, typed updates, original
optional slots and generation-tagged batches. The reader wire witness
connects those observations to the original frame and buffer spans
and distinguishes an absent index from a live index selecting a null
dictionary cell. A successful extension keeps all earlier batches
unchanged even when it uses a different buffer policy. [Proof interface][thms]

The pinned Lean output contains genuine RLE blocks in both shrinking
replacements, the append and all four records. PyArrow 26.0.1 verifies
both schema features, aligned buffer extents, every expanded buffer
against the uncompressed reference, and all dictionary snapshots and
slots. Native checks cover future and retired slots, type and generation
refusals and exact and one-under limits. The ordinary native test runs one
successful encode at exact caps. Explicit fixture export produces the
uncompressed reference and runs the remaining wire, physical and work
controls. [PyArrow oracle][oracle] · [Native controls][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Thms
mkdir -p /tmp/typed-zstd-replacement-streams
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-zstd-replacement-streams
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_replacement_stream_writer.py /tmp/typed-zstd-replacement-streams
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_replacement_stream_writer.py
