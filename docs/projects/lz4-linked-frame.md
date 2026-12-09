# Bounded linked LZ4 frame prerequisite

`Compression.Lz4Frame.Linked` composes the exact frame header, block
descriptor, optional block/content checksums and end marker with the bounded
history decoder from the raw linked profile. Its accepted dictionary-free
frame uses the standard block-size descriptor, has no external dictionary,
accepts the linked-block flag, and rejects independent flags, reserved
options, additional frames and trailing bytes through the existing exact
extent checks.

Each block is parsed with the existing frame body reader. Stored payloads
contribute directly to the evolving 64 KiB history. Compressed payloads use
`Lz4Raw.History.decodeBounded`, so matches can read the prior block and overlap the
current block. The result is concatenated in block order. `decodeCounted`
charges encoded and expanded bytes plus one unit per block against the
existing `Multi.Bounds` limits and returns the measured count. Content-size
and content-checksum checks are retained. The public `decodeBlocks_ordered`
theorem exposes the history-threaded block relation and exact output-room
consumption for every successful block list.

This standalone prerequisite keeps the existing independent multi-block,
one-block and Arrow IPC APIs unchanged. Arrow binding and producer-frame
interop belong to the next slice. The native profile uses an exact
dictionary-free linked frame with a stored first block and genuine
cross-block compressed match, then checks block quota, checksum and
independent-flag refusals. [Raw history profile](lz4-linked-block-history.md)

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Compression.Lz4Frame.Linked.Axioms parquet-flat-scan-regression
.lake/build/bin/parquet-flat-scan-regression
python3 scripts/lz4-linked-frame-oracle/check.py
```

The pinned liblz4 v1.10.0 check independently decodes the compressed payload
with the first stored block as its dictionary. Its SHA-256 pin is the exact
ten-byte stored-plus-compressed raw payload used by the native test, so the
cross-block match and current-block overlap are exercised. The Lean test
additionally checks the frame header, block checksum, content checksum, exact
extent and limits. The unedited PyArrow Arrow linked buffer from #7267 remains
a separate IPC observation. It is not rewritten or claimed as a standalone
frame round-trip by this prerequisite because the IPC body adapter is outside
this slice.
