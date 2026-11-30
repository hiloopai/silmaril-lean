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

The preflight pass sums all declared frame outputs and literal payload
lengths before any payload slicing, decompression or column allocation.
`expandedBytes` defaults to 64 MiB. The bounded Zstd reader uses the
descriptor's payload extent and declared output size as its exact input
and output caps, with a separate 8 MiB default window limit and a
configurable sequence-command limit per block. The reused frame profile
supports dictionary-free standard frames with raw, RLE and compressed
blocks, including stateful Huffman literals and sequence tables. A
checksum, when present, is checked. The expanded alternating bitmap,
values, offsets and data buffers go to the existing typed Arrow column
decoder, including its logical extent, UTF-8 and null-count checks.
[Zstd frame profile][zstd] · [Typed columns][body]

Errors retain the zero-based descriptor or column index where applicable.
A short body or length prefix and an invalid negative word are reported
at their respective layers. An output shorter than the Arrow prefix
returns `expandedLength` after a valid frame. An output over the
declared size is refused by the bounded Zstd decoder. Frame errors
retain the decoder's typed cause, including truncated blocks and
`trailingInput` for bytes or another frame after a complete frame.
The ordinary Arrow and mixed-flat parsers continue to reject compressed
records.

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
[Oracle][oracle]

| Carrier | SHA-256 on the tested Linux wheel |
| --- | --- |
| PyArrow ZSTD | `3bd93c6505a02753e09e213f7b8dfaed54e33af2d3bc663d580e81322f4d2ac1` |
| PyArrow plain | `11495a02a010195088e5daf713e8631a9cde2e080d8b09f07daa41e2f70761ca` |
| Independent | `be55f2d7ef5dadd940a613d785a36dd896fc78031692b4bd319385ef9ae03590` |

[message]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs
[defs]: ../../Silmaril/Formats/Arrow/BodyCompression/Defs.lean
[thms]: ../../Silmaril/Formats/Arrow/BodyCompression/Thms.lean
[zstd]: zstd-huffman-frame.md
[body]: ../../Silmaril/Formats/Arrow/Body/Defs.lean
[audit]: ../../scripts/arrow-ipc-zstd/Axioms.lean
[oracle]: ../../scripts/arrow-ipc-zstd/check.py
