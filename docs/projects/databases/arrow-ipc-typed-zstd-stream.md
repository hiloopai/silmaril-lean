# Bounded Arrow V5 typed dictionary streams with ZSTD

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.read`
opens little-endian V5 streams with flat plain UTF-8 or signed Int32 fields
and UTF-8 or signed Int32 dictionary bases. Each distinct schema ID has one
full base before any records. Indices use the existing signed and unsigned
8-, 16-, 32- and 64-bit layouts. The reader retains the bases in arrival
order, the fields in schema order and the complete record prefix through
exact modern EOS or the first refusal. Dictionary updates are outside this
profile. [Entry point][defs] · [Shared traversal][shared]

Every DictionaryBatch and RecordBatch selects BUFFER/ZSTD on its record
body. An omitted codec has the Arrow LZ4_FRAME default and is refused by
this entry point. The Schema features vector may be absent, empty or
contain only `COMPRESSED_BODY`. PyArrow 26.0.1 omits the feature on the
pinned producer stream. Native controls explicitly advertise it and check
the existing refusal of other features. [Arrow Message][message] ·
[Arrow Schema][schema]

An empty descriptor consumes no prefix. A nonempty descriptor starts
with a signed little-endian length word. The value `-1` selects the
following literal bytes. A nonnegative size selects one complete
dictionary-free standard Zstd frame with that exact output length and
payload extent. The inherited decoder accepts raw, RLE and compressed
blocks, checked literal and sequence tables, and an exact optional
checksum. It rejects skippable frames, external dictionary IDs,
concatenation and trailing bytes. Compressed matches obey the existing
strict `distance < Window_Size` check. PyArrow can emit frames outside
the checked window, output and work caps. [Zstd frame profile](../formats/zstd-huffman-frame.md) ·
[Frame preflight](arrow-ipc-zstd.md)

The typed traversal uses the same schema, frame, entry, record and
structural work checks as the LZ4 reader. It charges padded physical
body bytes and fixed work before inspecting the original body, then
limits planned expansion by both the remaining expansion and work
allowances. Zstd uses the existing per-buffer materialization, window
and command caps. Both base and record bodies debit the same cumulative
expanded bytes, compressed payload bytes, block headers, retained history
visits and entropy capacity. They also charge the codec observation
budget for rows and cells. The typed IPC limits control framing and
layout. The codec's schema-name byte cap is checked before typed names
are decoded. [Shared ZSTD accounting](arrow-ipc-zstd-stream.md)

`read_wire` witnesses exact physical Schema and frame intervals, each
codec preflight and budget transition, and the typed prefix at EOS or
its first refusal. `BodyWire.buffer_at` selects the original descriptor
span and exact logical bytes at the same ordinal. The base and record
witnesses relate those buffers to schema IDs and typed cells. The slot
proof retains the full-width index and original validity and separately
interprets a live reference, including a reference to a null base cell.
[Proof interface][thms]

The pinned PyArrow producer emits actual type-2 compressed blocks in
both dictionary and record bodies. The independently produced plain
stream uses the same batches and the existing plain fixture pin. Both
streams contain an empty second record. PyArrow reads both and compares
the typed bases, original slots, expansions and all corresponding
logical buffers. Native tests exercise a labeled literal-sentinel
substitution, the optional Schema feature, exact and one-under aggregate
caps, and a late invalid length preserving the previous record.
[Native tests][tests] · [Producer and hashes][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_zstd.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Thms.lean
[shared]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Compressed/Defs.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
