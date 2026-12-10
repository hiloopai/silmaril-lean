# Arrow IPC streams with bounded LZ4 frame blocks

`Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readAll`
reads a bounded modern little-endian Arrow IPC V5 stream with flat
signed Int32 and Utf8 fields, including nulls. The Schema admits
an absent features vector or the singleton `COMPRESSED_BODY`. Each
RecordBatch requires the `BUFFER/LZ4_FRAME` compression table. The reader
uses the existing primitive layout checks and the shared Arrow Events
collector. It separates schema opening errors from the first record
refusal after opening, with the original record ordinal and byte offset.
[Stream definitions](../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Stream/Defs.lean)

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
[Frame profile](../formats/lz4-frame-independent-blocks.md)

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
[Body laws](../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Thms.lean) ·
[Stream laws](../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Stream/Thms.lean)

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
[Oracle](../../../scripts/arrow-ipc-lz4-multi-oracle/check.py) ·
[Fixture hashes and per-record charges](../../../scripts/arrow-ipc-lz4-multi-oracle/fixtures.json)

Run with the [hash-pinned PyArrow wheel](../../../tests/formats/columnar-timestamp-wire/requirements.txt)
and a C compiler for the pinned liblz4 source.

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Axioms
make arrow-ipc-metadata-check
lake env leanchecker Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Readback
python3.13 -I scripts/arrow-ipc-lz4-multi-oracle/check.py
```

## Independent multi-block record writer

`Multi.Writer.emitBody` takes already materialized logical byte arrays
and produces the padded body and ordered descriptors for one record.
`Multi.Writer.emitRecord` also packs the stock flat signed Int32 and
UTF-8 column inputs and writes checked V5 BUFFER/LZ4_FRAME metadata. Its
result contains the record metadata and body. The oracle assembles one
whole stream from that result, the stock Schema frame and exact EOS.

A zero-byte array produces a zero-length descriptor with no prefix. A
nonempty array with a frame that reduces the padded buffer extent gets
its exact decoded size as a little-endian signed i64 prefix. The frame
uses the standalone 64 KiB independent writer's measured run and
stored blocks, exact content size and XXH32 checksums. When the frame
offers no padded savings, the writer emits signed i64 `-1` and the
literal bytes. Descriptor lengths exclude zero padding, and empty
descriptors can share the following offset. The one-block writer
retains its own entry point.
[Writer](../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Writer/Defs.lean) ·
[Independent frame writer](../formats/lz4-frame-independent-blocks.md#standalone-writer-with-run-compression)

The operation uses the counted reader's limit structure across the
whole body. Before scanning contents, it checks descriptor count,
total logical bytes, signed length width, per-buffer bytes, and
planning work. Frame planning retains the source cuts and choices for
candidate arrays. It computes the exact frame sizes without materializing
encoded payloads. The writer checks total padded physical bytes,
compressed payload bytes, total emitted LZ4 blocks, per-buffer
compressed-plus-decoded bytes, and total work before encoding or
packing the body. Literal and empty buffers consume zero emitted block
units. Arrays considered for compression still pay their planning work
when selected as literals.

The logical planning charge is four units per source byte and
descriptor plus the standalone planning charge for each candidate.
Final work adds the standalone assembly and validation charge for
each selected frame and 64 units per padded physical byte, decoded
byte, descriptor and emitted block for body packing and checked
expansion. These are conservative pass charges. In the typed path,
bounded row and field checks precede the stock shape and byte sizing.
The writer reserves another 32 units per logical byte, cell and
record metadata byte before allocating typed logical buffers.
The record metadata has its own IPC limit and the padded body must fit
both the IPC and codec body caps. The supplied source arrays or typed
columns are already materialized.

`emitBody_readback` binds the selected modes, measured charges, and
original ordered bytes. `Readback.packed_wire` proves exact descriptor
offsets and zero padding, while `Readback.decoded_wire` applies the
public counted reader's original span and budget witness.
`emitRecord_readback` additionally recovers the exact nodes, row count
and ordered nullable typed columns from the emitted metadata and body.
[Readback laws](../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Multi/Writer/Thms.lean)

The native controls include two compressed descriptors sharing a
block quota, a literal after an unsuccessful frame sizing, an empty
descriptor, and exact and one-under body and record caps. The standalone
stream fixture contains one 66,563-byte UTF-8 buffer with a 267-byte
match block and a 1,027-byte stored block. Pinned liblz4 v1.10.0 verifies
that sized payload, and PyArrow 26.0.1 reads the actual Lean carrier.
The oracle checks the original descriptors, zero padding, other
literal and empty buffers, signed endpoints, nulls and UTF-8.
[Oracle](../../../scripts/arrow-ipc-lz4-multi-writer-oracle/check.py)

```sh
roots='arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Thms
fixture_dir="$(mktemp -d)"
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures "$fixture_dir"
python3.13 -I scripts/arrow-ipc-lz4-multi-writer-oracle/check.py "$fixture_dir/lz4-multi-record-writer.arrows"
```
