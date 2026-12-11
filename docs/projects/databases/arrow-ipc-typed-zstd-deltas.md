# Bounded Arrow V5 typed dictionary streams with ZSTD appends

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.read`
accepts a little-endian flat typed V5 stream with one full base per distinct
dictionary ID, followed by ordered records and append-only deltas. Plain
fields use UTF-8 or signed Int32. Dictionary values use those same two
types, and indices use the existing signed and unsigned 8-, 16-, 32- and
64-bit layouts. Each append is decoded using the declared value type of its
ID. The reader retains original nullable index slots and uses only the
entries present at each record frame. [Entry point][defs]

Every dictionary and record body selects BUFFER/ZSTD. The schema accepts
an absent or empty features vector or a singleton `COMPRESSED_BODY`,
following the existing ZSTD reader. Dictionary deltas use the
`DictionaryBatch.isDelta` flag. A full dictionary after the initial bases is
refused. PyArrow 26.0.1 omits the schema feature vector on the pinned
producer streams. Its compressed messages identify the codec in each body.
[Earlier ZSTD profile](arrow-ipc-typed-zstd-stream.md) ·
[Arrow Message][message] · [Arrow Schema][schema]

The reader shares the existing compressed frame traversal and buffer
expander. Empty descriptors need no prefix, literal buffers use the signed
`-1` prefix, and other buffers have a checked dictionary-free ZSTD frame
of the declared expanded length. Full bases, appends and records use one
cumulative budget for padded physical bytes, expanded bytes, codec rows and
cells, compressed payload bytes, block headers, history visits and entropy.
The shared typed append check separately charges global entries, append
count, named-base copy work and binding updates. Structural frame work,
physical scanning and expansion debit the same remaining work allowance.
The existing frame and window limits apply to every update and record.
[Append accounting][append] · [ZSTD accounting](arrow-ipc-typed-zstd-stream.md)

The wire proof connects the schema, full bases, appends and records to
their original physical spans. It preserves the completed prefix before
the first refusal. At each event, the active dictionaries equal the replay
of the earlier events. The record proof interprets the original slots with
that snapshot and preserves the same batch under later appends. The slot
theorem connects the logical validity and data buffers to the original
full-width optional index and typed cell. An absent index and a live index
referencing a null base cell stay distinct, including live references in
required fields. [Proof interface][thms] · [Per-ID append lemmas][delta-thms]

The pinned PyArrow producer emits an Int32 append and a UTF-8 append at
different record boundaries, with genuine type-2 ZSTD blocks in both
updates and three record bodies. The oracle independently reopens the
compressed and uncompressed streams. It compares every logical buffer,
original index slot, typed value and per-batch dictionary snapshot.
Both pins are original producer bytes. Native negative controls edit a
copy of the compressed fixture to refuse a replacement, unknown or
wrong-layout update and a malformed payload, and move an append before
the initial bases. Native exact and one-under caps cover physical and
expanded bytes, codec bytes and blocks, entries, append count and copy
and traversal work. [Producer and readback][oracle] · [Native controls][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_deltas.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Defs.lean
[append]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Delta/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Thms.lean
[delta-thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Delta/Thms.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_deltas.py
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Delta/Tests.lean
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
