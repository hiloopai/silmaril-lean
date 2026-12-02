# Arrow IPC streams with bounded LZ4 frame blocks

`Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readAll`
reads a bounded modern little-endian Arrow IPC V5 stream with flat
signed Int32 and Utf8 fields, including nulls. The Schema admits
an absent features vector or the singleton `COMPRESSED_BODY`. Each
RecordBatch requires the `BUFFER/LZ4_FRAME` compression table. The reader
uses the existing primitive layout checks and the shared Arrow Events
collector. It separates schema opening errors from the first record
refusal after opening, with the original record ordinal and byte offset.
[Stream definitions](../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Stream/Defs.lean)

The opt-in `readAllLinked` entry point reuses the same schema, record,
descriptor and Events traversal while dispatching each compressed frame from
its actual block-independence flag. Linked frames use the bounded 64 KiB
history decoder from #7313. The original `readAll` entry point remains the
strict independent-block profile.

## Physical buffers and budgets

An empty descriptor has no prefix. For a nonempty descriptor a signed i64
prefix of `-1` passes through the remaining physical bytes as literal data.
A nonnegative word gives the exact expanded length of one frame.
Descriptors exclude inter-buffer padding and retain their original offsets
and lengths. The standalone decoder checks the LZ4 header, block and
content checksums and optional content size. Each block starts with empty
history. Stored and compressed blocks can occur in the same frame.
The strict decoder refuses linked blocks. `readAllLinked` admits
dictionary-free linked frames and retains the same external-dictionary,
skippable, concatenated-frame and trailing-byte refusals. One quota is debited
across all buffers and records, with no per-frame reset.
[Frame profile](lz4-frame-independent-blocks.md)

The existing one-block descriptor planner checks physical layout and
preflights compressed and expanded bytes before any payload is unpacked.
The default per-buffer cap is 2 MiB for compressed payload plus logical
output, or logical output alone for literals. The complete carrier cap
and the cumulative padded-body cap default to 64 MiB each. The
cumulative compressed cap is 8 MiB, excluding Arrow prefixes and padding.
The cumulative logical expansion cap is 64 MiB, including literals. The
reader also uses the common IPC metadata, field and per-record limits and
defaults to a total of 1,048,576 rows and 1,048,576 cells.

The block quota counts actual data blocks, including zero-byte stored
blocks, with a default of 4,096. Work charges one unit for each compressed
payload byte, expanded byte and data block, including expanded literal
bytes, with a default of 128 Mi units. Neither an empty descriptor nor an
EndMark consumes a block unit. The materialization and block limits apply
to each attempt using the remaining quota. A completed body debits the
same stream totals, so they are shared across both descriptors and
records.

`readNext_sound` identifies the original record interval, validated
descriptor layout and existing `Body.ColumnWire` interpretation over
expanded buffers. `BodyWire.buffer_at` pairs each original physical span
with its exact logical bytes and measured frame denotation.
`Record.event_agrees` preserves the ordered slots and row count.
`readAll_exact` and `Prefix.bounds` connect the standard Events collector
to the checked prefix, exact EOS or first refusal, and aggregate limits.
[Body laws](../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Thms.lean) ·
[Stream laws](../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Stream/Thms.lean)

This opt-in profile covers plain primitive streams. The ordinary reader
keeps its compression refusal and the existing one-block adapters retain
their admission profiles.

## Independent fixture and reproduction

The oracle pins two original PyArrow 26.0.1 streams over the same two
batches, one uncompressed and one using LZ4. In the produced LZ4 stream
the 66,560-byte UTF-8 buffer occupies two blocks with the linked flag set.
The labeled substitution replaces that buffer with a frame produced by
pinned liblz4 v1.10.0 using independent blocks, both optional checksums
and content size. The resulting frame has a 267-byte compressed block
and a 1,024-byte stored block. A separate buffer substitution inserts an
Arrow literal sentinel. The other payloads and Schema come from the
original producer. The script rewrites the affected body lengths and
buffer descriptors, and audits every substituted and untouched payload.

Pinned liblz4 verifies every LZ4 payload against the exact original
uncompressed buffer. PyArrow independently reads the positive carrier and
Lean compares its Events to the original flat uncompressed reader. The
original PyArrow linked carrier is read through `readAllLinked` and compared
with the uncompressed rows. Native controls check a shared quota across two
descriptors, linked stored history and overlap, the strict one-block and
independent-only refusals, exact and one-under stream quotas, and completed
prefixes on the linked carrier and a separately labeled content-checksum
mutation. The separate #7313 liblz4 oracle remains the evidence for an actual
cross-block reference because a linked flag alone does not prove history use.
[Oracle](../../scripts/arrow-ipc-lz4-multi-oracle/check.py) ·
[Fixture hashes and per-record charges](../../scripts/arrow-ipc-lz4-multi-oracle/fixtures.json)

Run with the [hash-pinned PyArrow wheel](../../tests/formats/columnar-timestamp-wire/requirements.txt)
and a C compiler for the pinned liblz4 source.

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Axioms
make arrow-ipc-metadata-check
lake env leanchecker Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Readback
python3.13 -I scripts/arrow-ipc-lz4-multi-oracle/check.py
```
