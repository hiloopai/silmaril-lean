# Checked Arrow IPC LZ4 frame buffers

`Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.readBody` expands one
little-endian Arrow IPC BUFFER/LZ4_FRAME body. The caller supplies the exact
declared body length and original ordered descriptors from a RecordBatch
or the RecordBatch inside a DictionaryBatch. The caller selects the codec
from the message's BodyCompression metadata. The returned logical buffers
retain their original physical descriptors, including the prefix and excluding
inter-buffer padding. [Definitions][adapter] · [Arrow IPC specification][arrow]

A zero-length descriptor represents an empty logical buffer without a prefix.
A nonempty descriptor has an eight-byte signed little-endian length word.
The value `-1` passes through the remaining bytes, and a nonnegative value
is the exact number of bytes the LZ4 frame must produce. The reader checks
body extent and alignment, compact byte-tree representation, descriptor
count, ordered nonoverlapping descriptor extents, and per-buffer and aggregate
byte caps before materializing any compressed payload. Descriptor and decode
errors report the ordinal in the original buffer list. Structural preflight
runs before frame decoding. [Arrow Message schema][message]

The frame decoder is the prerequisite for a typed compressed-dictionary
stream reader. It accepts a dictionary-free frame with independent blocks
and at most one stored or compressed block, or the EndMark alone. It checks
header flags, the block maximum and the XXH32 header checksum, and checks
the optional block checksum, content size and content checksum when present.
It checks the exact EndMark and trailer extent. A compressed block uses the
existing checked LZ4 raw decoder with empty history. The input cap limits
block parsing, and the declared output cap limits literal and match expansion.
Linked and multi-block frames, frame concatenation, skippable frames and
external dictionaries remain outside this profile. [Frame decoder][frame] ·
[LZ4 frame specification][lz4]
The standalone multi-block decoder has its own [bounded frame contract](../formats/lz4-frame-independent-blocks.md).

`readBody_sound` proves bounded expansion and ordered descriptor recovery.
`BodyWire.buffer_at` identifies the exact original body slice and its logical
output by ordinal. A compressed output has an exact envelope and checked
raw-block denotation over that original payload. The typed dictionary stream
reader, feature validation at Schema opening, and stream-wide budgets are
provided by the separate typed stream profile. [Proof interface][thms] ·
[Typed LZ4 streams](arrow-ipc-typed-lz4-stream.md)

## PyArrow interoperability

PyArrow 26.0.1 produces both pinned streams from the same two batches. They
interleave plain UTF-8, signed Int8-indexed UTF-8 dictionaries, plain signed
Int32, and unsigned UInt16-indexed signed Int32 dictionaries. The fixture
includes null indices, live selections of null cells, Int32 endpoints and
an empty second record. PyArrow independently reads back both streams and
the individual LZ4 frames. The native test compares every expanded logical
buffer byte-for-byte with the corresponding original descriptor in the
uncompressed stream. Both DictionaryBatch and RecordBatch bodies contain
actual compressed LZ4 blocks. [Fixture generator][fixture] · [Pins][manifest]

PyArrow emits BUFFER/LZ4_FRAME on the nested and ordinary RecordBatch
descriptors while omitting the Schema's `features` vector. The adapter
operates on already-selected descriptors and does not inspect Schema bits.
The current bounded Zstd stream policy permits absent features or
`COMPRESSED_BODY`. Python's PyArrow 26.0.1 IPC options do not expose C++'s
minimum-space-savings option, so the literal sentinel is a separate synthetic
native control. The native tests also mutate descriptor extents, declared
sizes and checksums and check that the byte caps apply before decode.
[Existing Zstd stream policy](arrow-ipc-zstd-stream.md)

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Axioms
make arrow-ipc-metadata-check
lake env leanchecker --fresh Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
python3 -I tests/formats/arrow-ipc/lz4-frame/fixture.py --regenerate
```

[adapter]: ../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Defs.lean
[frame]: ../../../Silmaril/Formats/Compression/Lz4Frame/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Thms.lean
[fixture]: ../../../tests/formats/arrow-ipc/lz4-frame/fixture.py
[manifest]: ../../../tests/formats/arrow-ipc/lz4-frame/manifest.json
[arrow]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/docs/source/format/Columnar.rst
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[lz4]: https://github.com/lz4/lz4/blob/ebb370ca83af193212df4dcbadcc5d87bc0de2f0/doc/lz4_Frame_format.md
