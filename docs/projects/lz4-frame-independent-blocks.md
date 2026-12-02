# Bounded independent-block LZ4 frames

`Silmaril.Formats.Compression.Lz4Frame.Multi.decode` reads one standard
version-1 LZ4 frame with the independent-block flag set. It accepts compressed
and stored blocks in wire order, including zero-byte stored blocks, and
accepts an empty frame. The header uses one of the four standard block
maxima of 64 KiB, 256 KiB, 1 MiB or 4 MiB. Both the stored payload size and
the decoded size of each block must fit the advertised maximum.
[Decoder](../../Silmaril/Formats/Compression/Lz4Frame/Multi/Defs.lean) ·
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
[Public laws](../../Silmaril/Formats/Compression/Lz4Frame/Multi/Thms.lean) ·
[One-block IPC profile](arrow-ipc-lz4-frame.md)

## Reproduction

Pinned liblz4 v1.10.0 produces and reads two frames with a 267-byte
compressed block that expands to 64 KiB followed by a 1,024-byte stored
block. One frame enables content size and both optional checksums. The
second omits these fields. The oracle compares all decoded bytes to
Lean's output and pins the original frame hashes. Native parser controls
cover exact and one-under budgets, checksum corruption, fresh raw
history after a stored block, truncation, unsupported flags, appended
frames and the existing one-block refusal.
[Oracle](../../scripts/lz4-frame-multi-oracle/check.py) ·
[Fixture hashes](../../scripts/lz4-frame-multi-oracle/fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Compression.Lz4Frame.Multi.Axioms arrow_ipc_metadata_tests
lake env leanchecker --fresh Silmaril.Formats.Compression.Lz4Frame.Multi.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/lz4-frame-multi-oracle/check.py
python3 -I scripts/lz4-raw-oracle/check.py
```
