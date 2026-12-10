# Bounded Arrow V5 typed LZ4 stream writing with dictionary replacements

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.emit`
writes flat little-endian V5 streams with one full UTF-8 or signed Int32
base per ID. The caller supplies the base order and the sequence of
appends, replacements and records. The writer supports the plain fields
and signed or unsigned 8-, 16-, 32- and 64-bit dictionary indices admitted
by the replacement reader. [Entry point][defs] · [Reader profile](arrow-ipc-typed-lz4-replacements.md)

The writer shares replacement planning with ZSTD. It checks the
declared layout and each record's slots against the dictionaries active at
that frame. An append retains the generation. A full replacement advances
only its own ID's generation and may shrink the dictionary. The planner
checks active entries separately from cumulative decoded entries and
charges copy and binding work before body encoding.
[ZSTD replacement writer](arrow-ipc-typed-zstd-replacement-stream-writer.md)

The Schema always advertises `DICTIONARY_REPLACEMENT` and
`COMPRESSED_BODY`. The shared LZ4 frame assembly uses measured, aligned
BUFFER/LZ4_FRAME descriptors and debits original physical bytes, expanded
bytes and work. The uniform-run policy emits empty descriptors, literal
`-1` buffers, or one independent compressed block under the 64 KiB block
descriptor for a uniform run when it saves padded bytes. The literal
policy emits empty and literal buffers. [LZ4 append writer](arrow-ipc-typed-lz4-delta-stream-writer.md)

The shared roundtrip proof recovers both features, caller-ordered bases
and updates, optional slots and generation-tagged batches through EOS.
The public reader's wire proof ties each event to its original frames and
buffers and distinguishes null indices from live indices selecting null
dictionary cells. Extending a successful input keeps all earlier
observations even if the later write chooses a different buffer policy.
[Proof interface][thms]

PyArrow 26.0.1 reads the pinned Lean output, including genuine compressed
LZ4 blocks in both typed shrinks, the append and all four records. It
checks the schema flags, buffer extents, expanded bytes against the
uncompressed reference, and all record snapshots and slots. The ordinary
native test checks one exact-cap emission, a retired slot, and cumulative
decode and expansion refusals. Explicit fixture export checks the
uncompressed reference and one-under wire, physical and work limits.
[PyArrow oracle][oracle] · [Native checks][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Thms
mkdir -p /tmp/typed-lz4-replacement-streams
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-lz4-replacement-streams
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_replacement_stream_writer.py /tmp/typed-lz4-replacement-streams
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_replacement_stream_writer.py
