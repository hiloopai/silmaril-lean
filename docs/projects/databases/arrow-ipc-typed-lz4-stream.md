# Bounded Arrow V5 typed dictionary streams with LZ4

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.read` accepts
modern little-endian V5 IPC streams with flat plain UTF-8 and signed Int32
fields and one or more distinct UTF-8 or signed Int32 dictionary IDs.
Dictionary indices use the existing signed or unsigned 8-, 16-, 32- or
64-bit layouts. One full typed base per ID precedes records. Field order,
base arrival order and record order are preserved. A null index and a live
index that selects a null base cell retain different original index
observations. [Entry point][defs] · [Arrow IPC format][arrow]

The Schema accepts an absent or empty features vector or the singleton
`COMPRESSED_BODY` feature. PyArrow 26.0.1 leaves the vector absent.
Each dictionary or record message in this profile has a BodyCompression
table selecting BUFFER/LZ4_FRAME. An omitted codec or method enum inside
that table takes the Arrow default. A descriptor can carry an empty
buffer, the signed `-1` literal sentinel, or an LZ4 frame. The frame profile
accepts the EndMark alone or one independent block, with the extent and
checksum rules of the checked decoder. Appends, replacements, batches
without the codec table, and other codecs are outside this entry point.
[Message schema][message] · [Buffer decoder](arrow-ipc-lz4-frame.md)

The separate opt-in `Mixed.Values.Lz4.Linked.read` entry point reuses this
typed traversal for dictionary and record bodies, dispatching linked or
independent frames and carrying one cumulative block/work quota across the
stream. The strict entry point and its wire laws remain unchanged. [Linked
profile](arrow-ipc-typed-linked-lz4-stream.md)

The existing typed reader budgets the carrier, schema width, rows, entries,
record count and structural work. The LZ4 profile also debits cumulative
physical body bytes, expanded bytes and work. Before any buffer
materialization it charges the current structural work, metadata length,
physical body length, and descriptor count. The checked body decoder sees
an expansion cap equal to the smaller of the remaining expanded allowance
and remaining work. Per-body and per-buffer codec limits still apply.
Schema opening and each frame envelope retain their own wire and metadata
caps. The returned failure names the original post-Schema ordinal and byte
offset. A buffer parser or codec error includes its descriptor ordinal.

`read_wire` witnesses the contiguous completed prefix and exact EOS or
next-frame refusal. `BodyWire.buffer_at` relates a logical descriptor to
the exact carrier bytes through the checked codec relation.
`ColumnsWireUsing.field_at` and `dictionary_slot` then relate that logical
buffer to the field's original width-sized word and validity bit, and the
selected cell to the base for the schema ID. The corresponding base theorem
relates the base's declared kind and typed cells to its own original body.
[Theorems][thms]

## Interoperability and refusals

The #6606 PyArrow 26.0.1 stream contains independent compressed blocks in
both DictionaryBatch and RecordBatch bodies. It interleaves plain UTF-8,
signed Int8-indexed UTF-8 dictionaries, plain signed Int32, and unsigned
UInt16-indexed signed Int32 dictionaries. The native test compares all
typed fields, bases, original optional indices and batches against the
pinned uncompressed producer stream. It covers both null routes, Int32
endpoints and an empty second record. The test uses the original producer pins.
[Pinned inputs][pins]

A labeled mutation substitutes two small compressed bitmaps with literal
sentinels and keeps all other descriptors and frame extents. The native
reader and PyArrow both recover the same typed observations. Other native
controls exercise feature signaling, codec/method refusal, base coverage
and IDs, exact EOS, cumulative limits, malformed descriptors, and a
false expanded size in the second record. Earlier batches survive the
second-record refusals. [Native tests][tests] · [Independent replay][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Axioms
lake build --wfail +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Axioms
make arrow-ipc-metadata-check
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
python3 -I tests/formats/arrow-ipc/lz4-frame/fixture.py --regenerate
python3 -I scripts/arrow-ipc-dictionary/typed_lz4.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4.py
[pins]: ../../../tests/formats/arrow-ipc/lz4-frame/manifest.json
[arrow]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/docs/source/format/Columnar.rst
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
