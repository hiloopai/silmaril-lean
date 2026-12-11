# Bounded Arrow V5 typed dictionary streams with ZSTD replacements

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.read`
opens flat little-endian V5 streams with UTF-8 or signed Int32 plain and
dictionary value fields and signed or unsigned 8-, 16-, 32- and 64-bit
indices. The stream supplies one full base per declared ID before its first
record or update. Afterwards, records, appends and full replacements can be
interleaved. Each update uses the layout declared for its existing ID.
[Entry point][defs]

An append retains that ID's slots and generation. A full replacement
discards its previous slots, advances its generation, and may shrink the
dictionary to zero cells. Records use the snapshot active at their frame.
A required index field may select a null dictionary cell through a live
slot. The original slot remains distinguishable from a null index.
[Typed replacement semantics](arrow-ipc-dictionary-mixed-values-stream.md#replacement-generations)

The Schema feature vector can be absent or contain either or both
`DICTIONARY_REPLACEMENT` and `COMPRESSED_BODY` once each, in either order.
A full update requires `DICTIONARY_REPLACEMENT`, following the existing
replacement reader's policy. Every dictionary and record body selects
BUFFER/ZSTD in its own metadata, as in the earlier typed ZSTD profiles.
This covers empty descriptors, literal `-1` buffers and exact checked
dictionary-free ZSTD frames subject to the existing codec and window caps.
[Arrow Schema][schema] · [Arrow Message][message] · [ZSTD profile](arrow-ipc-typed-zstd-stream.md)

The reader shares typed update admission and binding, compressed framing,
decompression and field decoding. Retired slots return active entry
capacity to the pool. Cumulative decoded entries, bytes, work, codec rows
and cells, compressed payload bytes, blocks and entropy remain charged.
The per-update preflight reserves named-dictionary copy and binding work
before expanding a body. Successful events carry the exact debit and
original wire span. The wire proof relates the full prefix to the first
refused frame or exact EOS, connects each replacement and optional slot to
the original buffers, and establishes that records use the replay of their
preceding events. [Proof interface][thms]

PyArrow 26.0.1 produces genuine compressed ZSTD blocks in both typed
replacements and all five record bodies. Its original compressed stream
omits the feature vector. The reader retains the earlier batch and
refuses the first unadvertised full update. A separately pinned
Schema-only edit advertises both features and keeps every body frame
byte-identical. PyArrow reads the original, the advertised edit and the
uncompressed producer reference. The oracle compares all logical buffers
and verifies dictionary snapshots and optional indices after reading all
five batches. A separate synthetic stale-slot control reuses a complete
record after a shrink. The native checks compare every compressed event
against the uncompressed reader, using just the replacement feature on the
plain reference schema. They also cover missing bases, wrong typed layouts
and exact and one-under budgets. [PyArrow oracle][oracle] · [Native checks][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_replacements.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Zstd/Replacement/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_replacements.py
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
