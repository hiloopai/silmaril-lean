# Bounded typed Arrow V5 stream emission with ZSTD

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.emit`
accepts the existing typed writer input and a buffer policy. It emits the
caller’s schema order, one full base per ID in the checked caller base order,
ordered records and a modern EOS. Flat plain UTF-8 and signed Int32 columns
can be interleaved with UTF-8 and signed Int32 dictionary values. Dictionary
indices use the existing signed and unsigned 8-, 16-, 32- and 64-bit layouts.
Dictionary updates are outside the stream profile.
[Writer][defs] · [Reader](arrow-ipc-typed-zstd-stream.md)

The writer advertises `COMPRESSED_BODY` and selects BUFFER/ZSTD on every
dictionary and record batch. It measures each physical descriptor from
the encoded body. Empty buffers have zero length. The literal policy
uses the signed `-1` sentinel for nonempty buffers. The uniform-run policy
uses the same sentinel for other data and selects a single dictionary-free
Zstandard RLE block when repeated bytes fit the 128 KiB block cap and save
padded body bytes. The frame has a four-byte content size, one segment,
no checksum and a window equal to its output size. The codec caps can
refuse a selected run. The standalone encoder also supports raw blocks.
[Buffer encoder](arrow-ipc-zstd-buffer-writer.md) · [Arrow Message][message]

Typed planning validates schema IDs, base types, field nullability,
equal record lengths, signed offsets and full-width live indices against
their own dictionaries. It reserves the schema, base, record and EOS
structural work. The codec pass checks name bytes, frame sizes, cumulative
padded body and wire bytes, expanded bytes, rows and cells, frame payload
bytes and ZSTD blocks, and per-buffer materialization and window limits.
The writer uses the stream reader's typed IPC framing limits and cumulative
codec budget. A single RLE block has no history or entropy-table work.
[Shared planning][shared] · [Reader accounting](arrow-ipc-typed-zstd-stream.md)

`emit_roundtrip` proves recovery by the public reader of the advertised
schema, full typed bases in the caller’s order, original optional index
slots, reference-expanded records and exact EOS. The reader's wire
witness connects those values to checked original frame and descriptor
spans and retains the distinction between an absent index and a live
reference to a null base cell. The selected-buffer theorem connects the
encoder’s exact physical slice to the original packed logical bytes.
Successful emission checks the typed reader result against the caller’s
expected observation. [Proof interface][thms]

The pinned test stream contains two bases and two records, including an
empty record. Its UTF-8 base data and plain Int32 record data contain
separate type-1 RLE blocks that each expand to 128 bytes. PyArrow 26.0.1
independently verifies both frames, their physical extents, the field and
record order, both dictionary value types, signed Int32 endpoints and
both routes to a null cell. Native controls check shape, index width and
bounds, along with exact and one-under aggregate and per-buffer caps.
[Native controls][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-zstd
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_stream_writer.py /tmp/typed-zstd/typed-zstd-stream-writer.arrows
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Writer/Defs.lean
[shared]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Compressed/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_stream_writer.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
