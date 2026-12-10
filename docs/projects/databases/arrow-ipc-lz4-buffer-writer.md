# Checked Arrow IPC LZ4 buffer emission

`Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.emit` accepts an
ordered list of physical buffer forms and returns one little-endian Arrow
BUFFER/LZ4_FRAME body and its descriptors. A caller supplies RecordBatch or
DictionaryBatch metadata. Descriptor starts are eight-byte aligned, gaps
are zero padded, and lengths exclude padding. [Encoder][writer] ·
[Arrow Message schema][message]

| Input | Physical representation |
| --- | --- |
| `.empty` | Zero-length descriptor with no prefix |
| `.literal bytes` | Eight-byte signed `-1` followed by the input bytes |
| `.stored bytes` | Positive uncompressed length followed by a frame containing one stored block |
| `.run byte count` | Positive uncompressed length followed by a frame containing one compressed distance-one match |

The frame forms use the 64 KiB independent-block descriptor, its XXH32
header checksum, and an exact EndMark. The compressed run starts with one
literal, extends it at distance one, then emits five final literals.
Counts from 13 through 65,536 satisfy the LZ4 tail constraints and block
maximum. The caller supplies a uniform run explicitly. General match
finding and linked or multiple blocks are outside this encoder profile.
[LZ4 frame specification][frame] · [LZ4 block specification][block]

Preflight checks source shape, block and signed 64-bit extent widths, buffer
count, per-buffer bytes and cumulative physical, compressed and expanded
bytes. The work budget charges one unit per descriptor plus the sum of those
three byte counts. These checks run before pieces or expanded runs are
materialized. Source byte trees use the shared compact representation check.
Successful emission also runs the bounded public expander and checks the
prefix routes and logical bytes. [Public expander](arrow-ipc-lz4-frame.md)

`piece_size` identifies the exact encoded size used in preflight.
`emit_sound` establishes acceptance and exact logical readback through
`readBody`. `Readback.packed` establishes the ordered padded layout and
`Readback.buffer_at` identifies the encoded slice and the actual expanded
buffer at the same ordinal. [Proof interface][thms]

The native regression emits a test-only V5 Int32 stream with all four buffer
forms. PyArrow 26.0.1 reads exact rows with nulls and both Int32 endpoints,
and its LZ4 codec independently decodes the compressed run and stored block.
The oracle checks the physical descriptors, prefixes, padding, block modes,
EndMarks and stream SHA-256. The fixture selects BUFFER/LZ4_FRAME in the batch
metadata and omits Schema features, matching the pinned PyArrow producer
policy. Typed compression is composed separately for full-base streams.
[Native regression][tests] · [PyArrow oracle][oracle]
· [Typed stream writer](arrow-ipc-typed-lz4-stream-writer.md)

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-lz4-writer
python3 -I scripts/arrow-ipc-dictionary/lz4_buffer_writer.py /tmp/arrow-lz4-writer/lz4-buffer-writer.arrows
```

[writer]: ../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/BodyCompression/Lz4Frame/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/lz4_buffer_writer.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[frame]: https://github.com/lz4/lz4/blob/ebb370ca83af193212df4dcbadcc5d87bc0de2f0/doc/lz4_Frame_format.md
[block]: https://github.com/lz4/lz4/blob/ebb370ca83af193212df4dcbadcc5d87bc0de2f0/doc/lz4_Block_format.md
