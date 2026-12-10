# Bounded Arrow V5 ZSTD stream writing with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.emit`
uses the [typed append writer input][planner] and the [typed ZSTD buffer
policy](arrow-ipc-typed-zstd-stream-writer.md). Emit one full UTF-8 or signed
Int32 base per schema ID in the caller's checked base order. The caller
then supplies records and typed appends in wire order. Plain columns may
be UTF-8 or signed Int32. Dictionary fields use signed or unsigned 8-,
16-, 32-, or 64-bit indices. [Entry point][defs]

The schema advertises only `COMPRESSED_BODY`. Dictionary updates set
`DictionaryBatch.isDelta` and every body declares BUFFER/ZSTD. Physical
descriptors measure the emitted buffers, including the Arrow length prefix
where present. The shared encoder uses zero-length descriptors for empty
buffers and signed `-1` prefixes for literal data. The uniform-run policy
selects one dictionary-free Zstandard RLE block for a uniform buffer of
at most 128 KiB when it saves padded wire bytes. The frame uses a single
segment, an explicit content size and no checksum. A selected run must
fit the configured block, buffer and window caps.
[Checked buffer encoder](arrow-ipc-zstd-buffer-writer.md) · [Arrow Message][message]

Typed preflight checks each append against its own schema ID and declared
value type. It uses the shared append transition to obtain the active
dictionary at each record. The writer checks wire representability
separately from bounds and field nullability. The planner reserves entries,
append count and structural work, including append copy, rebinding and EOS.
The codec pass uses the remaining work and cumulative wire, physical,
expanded, codec row and cell, payload and block allowances for all frames.
[Reader and accounting](arrow-ipc-typed-zstd-deltas.md)

Successful emission checks the public reader through exact EOS.
`emit_roundtrip` recovers the advertised schema, ordered bases, each exact
append and the original record slots. The reader wire witness connects
original frame and descriptor slices to expanded buffers and typed values
from the active schema ID. It retains the distinction between an absent
index and a live index selecting a null dictionary entry, including in a
required field. `emit_prefix` shows that extending a successfully emitted
stream preserves its earlier observations. [Proof interface][thms]

The pinned Lean output has three records and two appends. PyArrow 26.0.1
checks the dictionary snapshots and index slots after consuming both
appends. It independently decodes actual type-1 RLE blocks in both append
layouts and each record body and verifies the empty and literal forms.
Native tests compare to the uncompressed typed stream and check exact
and one-under limits, future indices, out-of-width indices in a large
enough active base, and wrong-layout appends. [Native controls][tests] ·
[PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-zstd-delta
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_delta_stream_writer.py /tmp/typed-zstd-delta/typed-zstd-delta-stream-writer.arrows
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Writer/Defs.lean
[planner]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Delta/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_delta_stream_writer.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
