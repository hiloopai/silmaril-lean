# Bounded Arrow V5 typed dictionary stream emission with LZ4

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.emit`
uses the flat typed writer's schema, full bases and record columns. The
schema can interleave plain UTF-8 and signed Int32 with UTF-8 or signed Int32
dictionaries. Each dictionary has a distinct ID and signed or unsigned
8-, 16-, 32- or 64-bit indices. Full bases follow the caller's checked
ID permutation, then records follow caller order through modern EOS.
[Entry point][defs] · [Typed reader](arrow-ipc-typed-lz4-stream.md)

The writer advertises the singleton `COMPRESSED_BODY` feature. A
BodyCompression table on every ordinary and nested RecordBatch selects
BUFFER/LZ4_FRAME using the Arrow enum defaults. Node counts, lengths and
null counts are those of the logical columns. Buffer vectors contain the
encoder's ordered physical offsets and lengths, including any signed
length prefix and excluding the eight-byte alignment padding. The
writer checks each metadata message against the public metadata parser.
[Arrow Schema][schema] · [Arrow Message][message]

The `.uniformRuns` policy chooses a real independent LZ4 block for a
uniform buffer within the encoder's 64 KiB profile when it reduces the
padded size. It writes empty descriptors for zero-length buffers and
literal sentinels for other buffers. The `.literal` policy uses the same
BODY compression metadata with empty descriptors and literal sentinels.
General LZ4 match finding and stored block selection are outside this
stream policy. [Buffer encoder](arrow-ipc-lz4-buffer-writer.md)

Shared typed preflight checks schema shape, layout, rows, dictionary
entries, nullability, signed UTF-8 offsets, index representability and
per-ID bounds. The shape pass prices a logical stream with room for
expanded bytes and alignment. Before packing each body, the writer checks
descriptor count, logical sizes and remaining expanded and work budgets.
It measures the chosen forms with the shared buffer encoder and debits
exact physical body bytes, full wire bytes and reader work before
assembling the compressed body. EOS, compressed metadata and the
advertised feature count toward the emitted wire limit. Per-buffer and
per-message codec bounds also apply.

`buffer_at` proves that emission of the selected forms recovers each
exact well-formed logical buffer at its original descriptor ordinal.
`emit_roundtrip` witnesses full public reader acceptance, the feature
vector, typed bases, original optional indices, reference expansion and
exact EOS. The reader's wire witness relates those observations to the
original frame, descriptor and expanded column slots. A null index is
distinct from a live index selecting a null base cell, including for a
required index field. [Theorems][thms]

The pinned fixture has a compressed UTF-8 base data buffer and a compressed
Int32 record data buffer. It also has literal sentinels, an empty record,
interleaved value types, signed and unsigned index fields, multibyte
strings, both Int32 endpoints and both null routes. PyArrow 26.0.1 reads
the emitted bytes and independently decodes both blocks. Native controls
exercise an out-of-width index with a sufficiently large base, a separate
bounds failure, a wrong typed base, unequal rows, required index validity,
and exact and one-under limits. [Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-lz4-writer
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_stream_writer.py /tmp/typed-lz4-writer/typed-lz4-stream-writer.arrows
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_stream_writer.py
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
