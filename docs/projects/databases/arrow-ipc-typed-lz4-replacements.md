# Bounded Arrow V5 typed dictionary streams with LZ4 replacements

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.read`
opens flat little-endian V5 streams with plain and dictionary UTF-8 and
signed Int32 fields. It accepts signed and unsigned 8-, 16-, 32- and 64-bit
dictionary indices. Each declared ID starts with one full typed base.
After all bases, records, typed appends and full replacements may be
interleaved. [Entry point][defs]

The reader shares scheduling, admission and proofs with the typed ZSTD
replacement reader. It uses the same checked BUFFER/LZ4_FRAME expansion and
typed body decoders as the LZ4 append-only reader. Empty descriptors and
signed `-1` literal buffers use the existing IPC rules. An LZ4 frame
can carry at most one independent stored or compressed block.
Linked blocks, multiple blocks, concatenation, skippable frames and
external dictionaries are outside this profile.
[ZSTD replacements](arrow-ipc-typed-zstd-replacements.md) · [LZ4 appends](arrow-ipc-typed-lz4-deltas.md)

The separate opt-in `Mixed.Values.Lz4.Linked.Replacement.read` entry point
reuses this lifecycle with linked/independent frame dispatch and one
cumulative base/update/record quota. [Linked replacement profile](arrow-ipc-typed-linked-lz4-replacements.md)

The Schema may omit its features or advertise either or both
`DICTIONARY_REPLACEMENT` and `COMPRESSED_BODY` once each, in either order.
A full update requires the replacement feature. The batch metadata selects
BUFFER/LZ4_FRAME for each dictionary and record body. A full update may
shrink to zero entries and advances only the named generation. An append
retains that generation. [Arrow Schema][schema] · [Arrow Message][message]

The next record resolves each original slot against the dictionary active
at its frame. A live slot selecting a null dictionary cell and an absent
index remain distinct. Active entry capacity can be reused after a shrink.
Cumulative decoded entries, padded physical bytes, expanded bytes, work,
copy and binding costs remain charged. The shared proof relates the original
schema, frame spans and physical buffers to typed updates and slots, tracks
each record's snapshot, and preserves completed batches and the earlier
observations through EOS or the first refusal. [Proof interface][thms]

PyArrow 26.0.1 produces genuine compressed LZ4 blocks in both typed
shrinking replacements and all five records. It also emits stored blocks
and empty descriptors. PyArrow omits the Schema features, so the checked
reader retains the first record and then refuses the unadvertised full
update. A separately pinned Schema-only edit adds both features and leaves
every following byte identical. The oracle reads both outputs and compares
every expanded buffer and snapshot against the existing uncompressed
producer pin. Native checks cover both null routes, an empty generation, a
missing base, a wrong-layout update, a retired required-field slot and exact
and one-under limits. [PyArrow oracle][oracle] · [Native checks][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_replacements.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_replacements.py
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
