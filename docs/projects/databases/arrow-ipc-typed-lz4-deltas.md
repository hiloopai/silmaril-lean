# Bounded Arrow V5 typed dictionary streams with LZ4 appends

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.read`
accepts flat little-endian V5 streams with plain UTF-8 and signed Int32
fields and UTF-8 or signed Int32 dictionary values. Dictionary indices
may be signed or unsigned 8-, 16-, 32- or 64-bit words. The reader
requires a full base for each declared ID before the append and record
sequence. Later dictionary batches must set `DictionaryBatch.isDelta`
and match the declared type for their ID. Each record uses the
dictionaries available when its frame is reached. [Entry point][defs]

The reader shares typed append traversal and proofs with the
[ZSTD delta reader](arrow-ipc-typed-zstd-deltas.md). The existing LZ4
profile checks BUFFER/LZ4_FRAME on every dictionary and record body.
The opening schema accepts an absent or empty feature vector or a
singleton `COMPRESSED_BODY`. PyArrow 26.0.1 omits the vector and identifies
LZ4_FRAME in each compressed batch's body metadata.
[Typed LZ4 reader](arrow-ipc-typed-lz4-stream.md) · [Arrow schema][schema]

The separate opt-in `Mixed.Values.Lz4.Linked.Delta.read` entry point reuses
this lifecycle with linked/independent frame dispatch and one cumulative
dictionary-plus-record quota. [Linked delta profile](arrow-ipc-typed-linked-lz4-deltas.md)

Each new body shares the remaining physical and expanded byte
allowances and the traversal work budget. Before expansion, the append
transition checks remaining entries, append count, and work to copy the
updated dictionary and refresh bindings. Frame and descriptor scans
debit work, and each logical output byte costs a further unit. The
shared LZ4 frame checks also limit each body's compressed payload and
each buffer's input plus output. [Shared traversal][shared] ·
[Append transition][append]

The decoder accepts an empty Arrow descriptor, an Arrow literal with a
signed `-1` prefix, or one exact LZ4 frame with at most one independent
stored or compressed block. It checks optional block and content
checksums and content size when present. Linked blocks, multiple
blocks, concatenation, skippable frames and external dictionaries are
outside this profile. [Frame checks](arrow-ipc-lz4-frame.md)

The wire proofs recover the original base and update frames, exact
compressed descriptor slices and logical values, and per-field
validity and full-width index words. A null index and a live reference
to a null base cell remain distinct in the trace, including live
references in required fields. Appending to an ID preserves earlier
slots and interpretation of completed batches. A localized refusal
retains the completed prefix and original frame ordinal and offset.
[Proof interface][thms]

Both pinned files are genuine PyArrow streams with two typed appends,
three nonempty records and an empty record. The oracle verifies actual
compressed blocks in both append layouts and all three nonempty
records. It compares each logical buffer against the corresponding
uncompressed output and independently reads back the original slots
and per-batch dictionaries. Small producer buffers use stored LZ4
blocks. A separately labeled edit replaces the Int32 delta bitmap
with an Arrow literal. Native controls check that edit, future-slot
lookup, wrong and early updates, malformed and linked frames, and
exact and one-under limits. [PyArrow oracle][oracle] · [Native tests][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_deltas.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Defs.lean
[shared]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Compressed/Delta/Defs.lean
[append]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Delta/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Thms.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_deltas.py
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Tests.lean
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
