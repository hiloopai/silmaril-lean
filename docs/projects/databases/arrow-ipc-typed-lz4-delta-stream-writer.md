# Bounded Arrow V5 LZ4 stream writing with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.emit`
takes the [typed append writer input][planner] and the existing [LZ4
buffer policy](arrow-ipc-typed-lz4-stream-writer.md). It emits one full
UTF-8 or signed Int32 base per schema ID in the caller's checked base
order, then caller-ordered appends and records. Plain fields may use
UTF-8 or signed Int32. Dictionary indices use the supported signed
and unsigned 8-, 16-, 32-, and 64-bit widths.
[Entry point][defs] · [Reader](arrow-ipc-typed-lz4-deltas.md)

Both dictionary and record bodies select BUFFER/LZ4_FRAME. The schema
advertises `COMPRESSED_BODY`, and appends set `DictionaryBatch.isDelta`.
Each descriptor measures its emitted buffer with the Arrow length prefix
where present. Empty buffers have zero-length descriptors. Literal
buffers use the signed `-1` sentinel. The uniform-run policy emits one
independent compressed block for eligible uniform buffers up to 64 KiB
when this saves padded body bytes. Other nonempty buffers use the literal
form. The standalone encoder also supports stored blocks.
[Checked encoder](arrow-ipc-lz4-buffer-writer.md) · [Arrow messages][message]

The shared planner validates each typed append against its schema ID
and checks every live record slot against the dictionary active at
that frame. It checks wire representability and field nullability
separately from bounds. It reserves append count, entries and work,
including dictionary copy and rebinding. The LZ4 assembler carries
the remaining wire, physical, expanded and work balances across all
frames. Each body also checks descriptor count, payload bytes and
per-buffer materialization. [Shared writer][shared]

Successful emission checks the original schema and public reader
through exact EOS. The public laws recover ordered bases and appends,
original optional slots and expanded batches. The reader witness
connects original frame and descriptor slices through LZ4 expansion
to the typed slots and values. It distinguishes null indices from
live indices selecting null cells, including in a required index
field. Extending a successfully emitted stream preserves its earlier
observations. [Writer proofs][thms] · [Reader proofs][reader]

PyArrow 26.0.1 independently reads the pinned Lean output and compares
each logical buffer with the uncompressed writer output. The pinned
stream exercises empty and literal descriptors and actual compressed
blocks in both typed appends and all three record bodies. Native tests
also cover future indices, wrong typed updates, indices that fit the
dictionary but exceed the wire width, and exact and one-under resource
limits. [Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/typed-lz4-delta
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_delta_stream_writer.py /tmp/typed-lz4-delta
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Writer/Defs.lean
[planner]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Delta/Writer/Defs.lean
[shared]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Compressed/Delta/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Writer/Thms.lean
[reader]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Delta/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_delta_stream_writer.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
