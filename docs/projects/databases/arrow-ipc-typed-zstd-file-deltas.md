# Bounded Arrow V5 indexed ZSTD files with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.readIndex`
opens a little-endian, flat V5 file whose dictionary and record bodies
select BUFFER/ZSTD. Plain fields and dictionary values may use UTF-8 or
signed Int32. Dictionary fields accept signed and unsigned 8-, 16-, 32-
and 64-bit indices. Each declared ID has one full typed base followed by
zero or more appends in dictionary-footer order. [Entry point][defs]

The file reader compares the opening schema against the normalized footer
schema, including the compression feature. Both copies may omit the
feature or specify `COMPRESSED_BODY`. The pinned PyArrow 26.0.1 producer
omits both vectors and selects ZSTD in each batch's compression metadata.
The shared buffer reader accepts empty descriptors, signed `-1` literal
buffers and exact dictionary-free ZSTD frames under a per-buffer window cap.
[Indexed codec policy](arrow-ipc-typed-zstd-file.md) · [Arrow Message][message]
· [Arrow Schema][schema]

The shared extent check sorts physical spans for overlap and bounds.
Dictionary and record ordinals remain in their own footer vectors. The
lifecycle pass refuses an unknown ID, a delta before its own base or a
second full dictionary for an ID. It reserves dictionary bytes, entries,
decode count, resulting-size copy cost and structural work. The codec pass
reserves cumulative physical bytes, expanded bytes, buffer scan and
expansion work, rows and cells, payload bytes, block headers, history and
entropy work across bases, appends and records before loading dictionaries.
[Indexed append lifecycle][updates] · [Shared reservation][reservation]

Every record uses the final dictionary for its schema ID. A record
physically before all dictionary blocks can therefore select an appended
slot. Proofs tie the base, delta and record at each footer ordinal to its
original descriptor and message, then through checked decompression to
its logical buffers and typed cells. The record slot proof recovers the
original validity and full signed or unsigned word. An absent index and
a live index selecting a null dictionary cell remain distinct, including
live null selections in required fields. Sequential and direct reads
agree through the first refused record. Later direct reads select their
own original descriptors and budgets. [Public laws][thms]

The compressed and uncompressed pins are genuine PyArrow files with two
typed dictionary IDs, three appends and four records. PyArrow independently
decompresses actual type-2 blocks in both delta layouts and all four record
bodies, then checks slots and expansions against the final dictionaries.
The separately pinned synthetic relocation moves the last physical
record ahead of all dictionaries and reverses two same-ID appends in the
footer. PyArrow and Lean both observe the changed slot interpretation.
The native tests also check a retained earlier record and later direct
reads after damage to a single buffer, a literal delta buffer, invalid
updates and exact and one-under limits, including the fixture's
2,372,473-unit entropy charge. [Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_delta_file.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Defs.lean
[updates]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Many/Delta/Defs.lean
[reservation]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_delta_file.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
