# Standalone Arrow V5 BUFFER/ZSTD RecordBatch reader

Import `Silmaril.Formats.Arrow.BodyCompression.Defs` and call
`BodyCompression.readBatch limits schema record body` with the paired V5
Schema metadata, RecordBatch metadata and exact wire body as three
`KBytes` slices. The profile accepts flat little-endian signed Int32 and
Utf8 fields in schema order, with their original names and nullability.
The Schema can omit its features or declare only `COMPRESSED_BODY`.
The record must contain a BodyCompression table with ZSTD (1) and
BUFFER (0). The IDL defaults are LZ4_FRAME and BUFFER. Nested fields,
dictionaries, variadic buffers and custom metadata are outside this
profile. Stream and file framing are the caller's responsibility.
[Message.fbs at `9e5d6978e9acf372cc989aaaf94e863fe8582c90`][message] ·
[Schema.fbs at the same pin][schema] · [Definitions][defs]

The reader checks the original body extent, node shape, row and cell
budgets, and all ordered, eight-byte-aligned descriptor intervals. A
descriptor of length zero contributes an empty buffer and consumes no
prefix. Each other descriptor starts with a signed little-endian 64-bit
word. A word of −1 selects the remaining bytes of that descriptor as a
literal. A nonnegative word declares the exact size of one Zstandard
frame's output. Prefixes, gaps and inter-buffer padding are outside the
expanded buffers. A declared size of zero still requires a valid frame
when the descriptor includes a prefix.

The first preflight pass sums all declared frame outputs and literal
payload lengths before slicing any payload. `expandedBytes` defaults to
64 MiB. A second pass budgets Zstd history work across descriptors before
decompressing the first buffer. `historyWork` defaults to 512 Mi
byte-element visits and can be tuned independently of the expansion cap.
Single-block frames, literal buffers and empty descriptors charge zero.
The bounded Zstd reader uses the descriptor's payload extent and declared
output size as its exact input and output caps. `zstdWindow` defaults to
8 MiB, and `commandsPerBlock` defaults to `131072 / 3`. The frame profile
supports dictionary-free standard frames with raw, RLE and compressed
blocks, including stateful Huffman literals and sequence tables. A
checksum, when present, is checked. The expanded bitmap, values, offsets
and data buffers go to the existing typed Arrow column decoder, including
its logical extent, UTF-8 and null-count checks.
[Zstd frame profile][zstd] · [Typed columns][body]

## History work

The history scan uses the checked frame opener and the 24-bit block
header parser. It checks the physical block maximum and the available
wire extent before charging each block. It skips one payload byte for RLE
and the encoded block size for raw and compressed blocks. Each scan has
one forward pass over the block chain with a decreasing wire byte count.
The existing body byte cap bounds the payloads converted to lists for
this pass. The scan stops at the first last bit or an invalid or
incomplete physical block. The frame decoder diagnoses malformed frames
from the original bytes, including the trailer and content size.
[Preflight][defs] · [Checked frame opener and block headers][checked]

Let `r` be the bound on retained bytes before a block, `W` the parsed
window, and `D` the Arrow length word. History starts empty for each
descriptor. The frame opener rejects nonzero dictionary IDs. The parsed
window sets a capacity and allocates no history. After a nonterminal block,
the scan updates `r` to `min(W, D, r + b)`, where `b` is the raw or RLE
regenerated size or `min(W, 128 KiB)` for a compressed block. This bounds
actual history by induction. Each accepted block emits at most `b` and
receives only the remaining output budget, so its successor retains at
most `W`, `D`, and the previous history plus its output. The bound also
covers the prefix reached before a later decoder error.
[Window parsing][header] · [Frame dispatch][huffman]

Every block, including the last, charges `2r` for `History.advance`.
Appending to the previous array can copy its incoming elements, and
`extract` copies the retained suffix, including up to `r` old elements
even when the block emits zero bytes. Compressed blocks charge another
`3r` for the first copy on mutation in `Sequence.execute`, conversion of
the entire work array to a list, and dropping the old list prefix. The
sequence loop passes its work array forward with exclusive ownership
after its first push. A subsequent growth copy occurs at a capacity at
least twice the size at the first copy, and later capacities grow
geometrically. If a later growth occurs, the block has already pushed
at least as many bytes as the incoming history contained. The sum of
later growth copy sizes is then linear in bytes pushed in the block.
Match reads also consume one emitted byte per iteration. The
remaining history work is linear in newly emitted bytes, which the
aggregate expansion cap bounds. The charge counts byte-element visits in
the history paths. Input parsing and other decoder work use their existing
limits. [History advance][history] · [Compressed block execution][compressed] ·
[Sequence execution][sequence] · [Lean array operations][array] · [Lean runtime growth][runtime]

Errors retain the zero-based descriptor or column index where applicable.
A short body or length prefix and an invalid negative word are reported
at their respective layers. `historyWorkLimit charged limit` reports the
first cumulative charge that exceeds the cap. It can take precedence
over a later frame diagnostic, including a decoding error in an earlier
buffer. An output shorter than the Arrow prefix returns `expandedLength`
after a valid frame. An output over the declared size is refused by the
bounded Zstd decoder. Frame errors retain the decoder's typed cause,
including truncated blocks and `trailingInput` for bytes or another
frame after a complete frame. The ordinary Arrow and mixed-flat parsers
continue to reject compressed records.

`readBatch_sound` proves the checked metadata and node layout are retained,
that the expanded view covers the descriptors in their original order,
that the actual aggregate length fits the preflight cap, and that each
column satisfies the typed Arrow relation on its expanded buffers.
`BatchWire.buffer_at` relates a descriptor ordinal to its original wire
interval and exact expanded bytes, with a single-frame wire witness for
compressed payloads. [Theorems][thms] · [Axiom audit][audit]

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Arrow.BodyCompression.Thms +Silmaril.Formats.Arrow.BodyCompression.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-ipc-zstd/Axioms.lean
python3 -m pip install pyarrow==26.0.1 flatbuffers==25.12.19
python3 -I scripts/arrow-ipc-zstd/check.py /tmp/arrow-ipc-zstd
```

The little-endian oracle writes genuine PyArrow ZSTD and plain streams.
PyArrow opens the ZSTD stream and supplies the expected schema and values.
The plain stream supplies exact expanded bytes at every descriptor,
including those of the explicit zero-row batch. A separate FlatBuffers
builder and hand-encoded RFC 8878 raw frames exercise literal and empty
descriptors, an empty frame with its own prefix, nonzero padding, and
typed failures. The aggregate-limit control puts a malformed frame
before a later buffer and checks that the whole-batch cap takes precedence.
The history fixture keeps the same 31 expanded bytes and typed values.
Its two multiblock frames charge 56 and 28 visits. PyArrow reads the batch,
and Lean accepts it at cap 84 and returns `historyWorkLimit 84 83` at cap
83. A bad suffix on the first frame confirms the history preflight runs
before the first frame is decoded.
[Oracle][oracle]

| Carrier | SHA-256 on the tested Linux wheel |
| --- | --- |
| PyArrow ZSTD | `3bd93c6505a02753e09e213f7b8dfaed54e33af2d3bc663d580e81322f4d2ac1` |
| PyArrow plain | `11495a02a010195088e5daf713e8631a9cde2e080d8b09f07daa41e2f70761ca` |
| Independent | `be55f2d7ef5dadd940a613d785a36dd896fc78031692b4bd319385ef9ae03590` |
| History work | `31a8f3b2185c4cb174aff71fbb9c6babf6566ed8abefd27de10030a9ae8740ef` |

[message]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs
[defs]: ../../Silmaril/Formats/Arrow/BodyCompression/Defs.lean
[thms]: ../../Silmaril/Formats/Arrow/BodyCompression/Thms.lean
[zstd]: zstd-huffman-frame.md
[checked]: ../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Defs.lean
[header]: ../../Silmaril/Formats/Compression/Zstd/Defs.lean
[huffman]: ../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Huffman/Defs.lean
[history]: ../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Rle/Defs.lean
[compressed]: ../../Silmaril/Formats/Compression/Zstd/CompressedBlock/Defs.lean
[sequence]: ../../Silmaril/Formats/Compression/Zstd/Sequence/Defs.lean
[array]: https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Init/Data/Array/Basic.lean#L1490-L1521
[runtime]: https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/runtime/object.cpp#L2827-L2875
[body]: ../../Silmaril/Formats/Arrow/Body/Defs.lean
[audit]: ../../scripts/arrow-ipc-zstd/Axioms.lean
[oracle]: ../../scripts/arrow-ipc-zstd/check.py
