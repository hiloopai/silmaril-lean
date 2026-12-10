# Bounded independent-block LZ4 frames

`Silmaril.Formats.Compression.Lz4Frame.Multi.decode` reads one standard
version-1 LZ4 frame with the independent-block flag set. It accepts compressed
and stored blocks in wire order, including zero-byte stored blocks, and
accepts an empty frame. The header uses one of the four standard block
maxima of 64 KiB, 256 KiB, 1 MiB or 4 MiB. Both the stored payload size and
the decoded size of each block must fit the advertised maximum.
[Decoder](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Defs.lean) ·
[Pinned frame specification](https://github.com/lz4/lz4/blob/ebb370ca83af193212df4dcbadcc5d87bc0de2f0/doc/lz4_Frame_format.md)

The shared header parser verifies the XXH32 header checksum. When
advertised, the block checksum covers that block's stored payload and the
content checksum covers the concatenated decoded bytes. Optional content
size must equal the caller's expected size. The decoder always requires
that expected size, including when the content-size field is absent.
The exact EndMark and optional four-byte trailer exhaust the supplied input.
The decoder refuses linked blocks and Dictionary ID or reserved flag bits
with a flag error, invalid block descriptors with a descriptor error,
skippable frames with a magic error, and second frames or trailing bytes
with a trailer-extent error.

## Bounds and checked output

The caller supplies five quantities in addition to the expected decoded
size.

| Quantity | Check |
| --- | --- |
| `compressedSize`, `compressedLimit` | The declared encoded extent must match the whole input and fit the cap. An exact bounded scan stops at the extent. |
| `outputLimit` | The expected decoded size must fit the cap. Each block receives the smaller of the remaining output allowance and the header maximum. The EndMark requires the exact aggregate output size. |
| `blockLimit` | Each data block consumes one unit before its payload is read. EndMark consumes zero. |
| `workLimit` | Encoded bytes plus expected decoded bytes plus the number of data blocks. The byte charge precedes parsing and the remainder limits block traversal. The raw token loop also uses its own compressed-byte fuel. |

The work units account for the bounded byte and block passes. They are
independent of wall-clock timings. Compressed blocks reuse the raw LZ4
grammar and expander with empty history. The output-capped raw entry point
checks compressed length, match offsets and tail requirements, and
checks literal and match room before expansion. This lets the enclosing
frame validate the exact aggregate even when a compressed block's output
size is unknown before decoding.

`Multi.decode_sound` reconstructs the original input as the exact header,
ordered block size words, payloads and optional checksums, EndMark and
trailer. It pairs each block with its output under the per-block maximum.
Stored blocks contribute their exact payload bytes. Compressed blocks have
the checked raw denotation starting with an empty history. The
concatenation is the public result and the theorem establishes the exact
frame and output lengths and all four caps. The one-block decoder and
Arrow IPC expansion retain their existing admission profiles.
[Public laws](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Thms.lean) ·
[One-block IPC profile](../databases/arrow-ipc-lz4-frame.md)

## Reproduction

Pinned liblz4 v1.10.0 produces and reads two frames with a 267-byte
compressed block that expands to 64 KiB followed by a 1,024-byte stored
block. One frame enables content size and both optional checksums. The
second omits these fields. The oracle compares all decoded bytes to
Lean's output and pins the original frame hashes. Native parser controls
cover exact and one-under budgets, checksum corruption, fresh raw
history after a stored block, truncation, unsupported flags, appended
frames and the existing one-block refusal.
[Oracle](../../../scripts/lz4-frame-multi-oracle/check.py) ·
[Fixture hashes](../../../scripts/lz4-frame-multi-oracle/fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Compression.Lz4Frame.Multi.Axioms arrow_ipc_metadata_tests
lake env leanchecker --fresh Silmaril.Formats.Compression.Lz4Frame.Multi.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/lz4-frame-multi-oracle/check.py
python3 -I scripts/lz4-raw-oracle/check.py
```

## Standalone stored-block writer

`Multi.Writer.emit` takes an immutable `ByteArray` and emits one V1 frame
with independent 64 KiB blocks. Each full block consumes 65,536 source
bytes and the last block consumes any remainder. The writer emits
stored size words, including for compressible input. Its fixed header
advertises the unsigned 64-bit content size and both optional checksums.
The required header checksum covers the descriptor. The per-block
XXH32 covers the block payload and the content XXH32 covers the original
source. Empty input emits a 23-byte frame with content size zero, no data
blocks, and a content checksum after EndMark.

For source size `n` and block count `k = ceil(n / 65536)`, the exact
encoded size is `23 + n + 8*k`. The preflight checks the content-size
field width and the inclusive decoded, block-count, encoded and work
caps using the array's size before copying any bytes. The defaults are
8 MiB decoded, 128 blocks, 9 MiB encoded and 288 Mi work units. The work
charge is `16 * (encoded + decoded + blocks)`, a conservative allowance
for the linear byte and block passes in partitioning, assembly,
checksums and the checked readback. The source array is already
materialized. Admitted writes allocate byte lists for the frame and
run the independent reader once with the same caps.

`preflight_refusal` preserves the preflight error. `emit_readback`
relates successful emission to the public reader's exact block count
and original bytes, and `emit_wire` gives the reader's exact consumption
and budget witness. `emit_layout` describes the original header,
adjacent size words, payload extents and checksums, exact source
concatenation, EndMark, and trailer. `StoredBlocks.block_at` identifies
the exact encoded and source intervals by block ordinal. Compressed
data blocks, linked encoding and IPC binding are outside this writer profile.
[Writer](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Writer/Defs.lean) ·
[Public laws](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Writer/Thms.lean)

The native controls use two full blocks and a short tail, a corrupted
stored payload, zero-block empty input and exact and one-under caps.
The pinned liblz4 v1.10.0 oracle decodes actual Lean output and checks
the flags, content size, every stored word and payload, exact EndMark
and trailer extent, and the original bytes. It pins the emitted hashes
for an empty frame, one exact-size block and two full blocks with a
short third block.
[Writer oracle](../../../scripts/lz4-frame-multi-oracle/check_writer.py)

```sh
roots='parquet-flat-scan-regression +Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Thms
python3 -I scripts/lz4-frame-multi-oracle/check_writer.py
```

## Standalone writer with run compression

`Multi.Writer.Compress.emit` uses the same independent 64 KiB cuts,
content-size field, and XXH32 checksums as the stored writer. For a
homogeneous cut of at least 13 bytes it measures the existing raw
distance-one representation, which emits one literal, an overlapping
match, and five final literals. It chooses that representation only if
the payload is strictly smaller than the source cut. Other cuts use
stored blocks. Empty input yields the same 23-byte frame as the
stored writer. The compression profile is limited to homogeneous cuts.

The input array is already materialized. The initial preflight checks
its 64-bit size, total decoded bytes, block count, minimum envelope
size, and planning work before conversion to a list. Planning retains
the source cuts and the choice for each cut. It scans for homogeneity
and measures the raw representation without allocating encoded
payloads. For `k` cuts and encoded payload sizes `pᵢ`, it checks the exact
carrier length `23 + 8*k + Σ pᵢ` and the full work charge before encoding
the blocks or constructing the carrier. Each assembled payload is at
most the size of its source cut. The admitted path allocates
intermediate blocks and validates their checksums and interpretation,
including one raw expansion per compressed block, then reads the
whole carrier with the public independent reader.

The default limits are 8 MiB decoded, 128 blocks, 9 MiB encoded, and
640 Mi work units. Planning reserves `8 * (decoded + blocks)`.
The final charge adds `32 * (encoded + decoded + blocks)` for the
bounded passes in encoding, checksums, block verification and full
readback. Both checks use the same work cap across the entire frame.
The work units describe byte and block passes. The encoded cap covers
the final carrier, while the source and selected payload sizes bound
the intermediate byte lists.

`choose_size` and `assemble_size` prove the payload and envelope
measurements. `emit_readback` and `emit_wire` relate the emitted
carrier to exact same-cap consumption. `BlocksWire.block_at` and
`BlocksWire.reconstruct` identify the original compressed or stored
intervals and their source cuts. Each compressed block has the raw LZ4
denotation with empty history. The existing one-block Arrow writer
shares the raw run helper for its original profile.
[Writer](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Writer/Compress/Defs.lean) ·
[Public laws](../../../Silmaril/Formats/Compression/Lz4Frame/Multi/Writer/Compress/Thms.lean)

Pinned liblz4 v1.10.0 decodes a 66,117-byte Lean-emitted frame containing
two 267-byte compressed blocks around a 65,536-byte stored block. The
oracle checks the two offset-one match sequences, their final literals,
exact physical extents and the full 196,608 decoded bytes. It also
checks empty parity against the stored writer pin. The native controls
exercise exact and one-under cumulative quotas and a short run that
uses stored encoding.
[Compression oracle](../../../scripts/lz4-frame-multi-oracle/check_compressed_writer.py)

```sh
roots='parquet-flat-scan-regression +Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Thms
python3 -I scripts/lz4-frame-multi-oracle/check_compressed_writer.py
python3 -I scripts/lz4-frame-multi-oracle/check_writer.py
```
