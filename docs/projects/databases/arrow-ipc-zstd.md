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
payload lengths. A second pass parses frame and block headers and charges
aggregate block, history and entropy work. A final pass budgets the bytes
that will be materialized, including a compressed descriptor's suffix.
All three passes finish before the first payload is expanded. The bounded
Zstd reader uses the descriptor's payload extent and declared output size
as its exact input and output caps. The frame profile
supports dictionary-free standard frames with raw, RLE and compressed
blocks, including stateful Huffman literals and sequence tables. A
checksum, when present, is checked. The expanded bitmap, values, offsets
and data buffers go to the existing typed Arrow column decoder, including
its logical extent, UTF-8 and null-count checks.
[Zstd frame profile][zstd] · [Typed columns][body]

## Profile limits

| Limit | Default | Charge |
| --- | --- | --- |
| `observation.ipc` | 1 MiB metadata per message, 64 MiB body, 1,024 fields, 1 Mi rows | Existing IPC sizes and shape |
| `observation.totalRows`, `observation.totalCells` | 1 Mi each | Rows and field-count times rows, including null cells |
| `schemaNameBytes` | 8 MiB | Name spans including repeated references to one string |
| `expandedBytes` | 64 MiB | Sum of Zstd declarations and literal payload lengths |
| `blocks` | 4,096 | One per physical three-byte block header, including empty and terminal blocks |
| `historyWork` | 512 Mi visits | Retained history copied or traversed across blocks |
| `entropyWork` | 2 Mi units | Compressed block table construction and literal and command capacities |
| `bufferBytes` | 2 MiB | Per Zstd buffer, payload bytes plus declared output. Per literal, payload bytes |
| `compressedBytes` | 8 MiB | Sum of Zstd payload extents, including trailing bytes in those extents |
| `zstdWindow`, `commandsPerBlock` | 8 MiB, `131072 / 3` | Advertised window and per-block sequence count |

The opt-in batch reader accepts compact `KBytes` for all three input slices.
Leaves hold at most 4,096 bytes and their packed naturals fit in 4,096 bytes.
Internal nodes cover at least one byte, with at most 32 internal nodes per
path. `KBytes.ofChunks` with bounded chunks and `include_bytes` produce
this form. The reader first checks the cached root lengths of the schema
metadata, batch metadata and body, in that order. The typed `metadataBytes`
and `bodyBytes` limits take precedence over representation errors and
malformed metadata. After parsing the batch metadata, the reader checks
the cached body length against the declared length and checks its alignment
before inspecting the body tree. A short body returns `truncated`. An
in-cap body with extra bytes or unaligned length returns `bodyLength`.
For admitted extents the reader checks the tree structure, then uses
checked lookups whose cost is bounded by the path and leaf sizes. The
current observation default of one Mi cell is specific to this entry point.
The ordinary Arrow, mixed-flat and Zstd entry points retain their own limits.
[Definitions][defs] · [Kernel byte representation][kbytes]

The direct compressed metadata readers `readSchema`, `schemaNameBytes` and
`readMetadata` check the cached length against `metadataBytes` before
validating the tree. `readBatch` checks the compact tree representation.
[Metadata readers][metadata]

## Frame work

The scanner reads the frame descriptor byte to size the envelope. It
copies only the magic and frame header, at most 18 bytes, into the checked
frame opener. Both paths use the same payload span, the same opener and
the same 24-bit block parser. `framePrefix_exact` proves the opener's
preflight input is the corresponding prefix of the bytes passed to the
decoder. The scanner reads the three block header bytes by index and
charges one block as soon as it finds a complete header. It checks the
physical block maximum and remaining span before charging history and
entropy. It advances by one payload byte for RLE and by the encoded size
for raw and compressed blocks. It stops at the first last bit or an
invalid or incomplete physical block. The exact decoder diagnoses the
frame, including its trailer and content size.
[Preflight][defs] · [Exact prefix theorem][thms] · [Checked frame opener and block headers][checked]

For each complete type-2 block, the entropy charge adds 65,536 units for
fixed table work, then the block's literal and command capacities. The
scanner uses the decoder's block limits with the full Arrow declaration as
an upper bound on the remaining output. This includes a compressed block
that emits zero bytes or fails during entropy decoding. At the defaults,
at most 32 type-2 blocks fit and their combined literal and command
capacities fit in two Mi units. Huffman searches up to 256 codes of at most
11 bits per symbol. The sequence path uses at most 512, 256 and 512 rows
for its three FSE tables. Per-symbol and per-command costs depend on the
tables and stream. The charge units are capacity bounds, with no elapsed
time guarantee.
[Block dispatch][huffman] · [Huffman symbol reader][huffman-symbol] · [Sequence tables][seq-tables]

## History work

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
the history paths. An empty descriptor, a literal buffer and the first
block of each frame charge zero history visits.
[History advance][history] · [Compressed block execution][compressed] ·
[Sequence execution][sequence] · [Lean array operations][array] · [Lean runtime growth][runtime]

## Materialization

`readBatch` receives the original immutable `KBytes` from the caller. The
structural check and descriptor planning traverse the source without
unpacking its body. Preflight uses bounded temporary header bytes, three
indexed reads per block and one batch counter per kind of work. The native
oracle is a fixture verifier. Its callers supply size-bounded files, which
the loader reads in full before invoking `readBatch`. The loader holds a
packed `ByteArray` and constructs a balanced tree in 256-byte chunks with a
temporary byte list per chunk.

Each admitted frame still uses the predecessor's `List UInt8` input and
output, temporary block data, history arrays, entropy tables and commands.
The reader expands one descriptor at a time and packs its output into
256-byte leaves before the next descriptor. With default limits each
frame's input plus declared output is at most two MiB of octets, with
multiple native list and array representations possible during decoding
and packing. A list cons uses three machine words on the measured 64-bit
runtime. The frame's live history is bounded by the smaller of the window
and its declaration. `compressedBytes` bounds cumulative wire conversion
even for a frame with a large suffix. The frame and block caps bound the
remaining reads, list traversal and bookkeeping. Checksum stripes inspect
only a fixed-width prefix each time, making verification linear in frame
output. The streaming-equivalence proof uses the same stripe equation as
before. [Packing and decode][defs] · [xxHash stripes][xxhash] · [xxHash proof][xxproof]

The reader can retain up to 64 MiB of logical expanded bytes across
compact output buffers, plus the caller's input and typed observations.
Literal buffers use slices of the original tree. Each non-null Utf8 cell
can temporarily materialize a list and byte array for its entire value,
which fits within `bufferBytes`. Checked monotone offsets bound the total
text in a batch by its expanded Utf8 buffers. Column construction retains
lists of up to `observation.totalCells` boxed observations. Field names
share the `schemaNameBytes` budget, with one list and byte array possible
for the current name within its one-message metadata extent. These limits
bound the main allocation sizes and work counts. Peak process RSS also
includes Lean's allocator, the caller's source and the result it keeps.
[Typed columns][body] · [Name spans][metadata]

Errors retain the zero-based descriptor or column index where applicable.
A short body or length prefix and an invalid negative word are reported
at their respective layers. `blockLimit`, `historyWorkLimit`,
`entropyWorkLimit` and `compressedBytesLimit` carry the first cumulative
charge above their cap. `bufferBytesLimit` also carries the descriptor
index. A preflight limit can take precedence over a decoding error in an
earlier buffer. An output shorter than the Arrow prefix returns `expandedLength`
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
lake build --wfail arrow_ipc_zstd_resource
python3 -I scripts/arrow-ipc-zstd/check_resource.py /tmp/arrow-ipc-zstd-resource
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
before the first frame is decoded. The same carrier accepts seven blocks
and refuses at six. A schema that shares one four-byte string across three
fields checks the name budget at 12 and 11 bytes.
[Oracle][oracle]

The native resource check uses fresh Linux processes and GNU `time`.
It compares load-only and full reads at 256 KiB and 8 MiB, with both
reads refusing on their second block. The large body must stay within
16 MiB of its load-only peak. The empty-block cases exercise 4,096,
4,097 and 262,144 blocks, all of which regenerate zero bytes. Accepted
controls exercise checksummed raw frames, a near-full cell budget and a
2 MiB literal Utf8 value. The TSV records each run's peak RSS, process
CPU and wall time. [Native regression][resource]

To compare with the prior implementation, build the same native resource
driver against the prior head. The resource mode is independent of the
new per-case oracle limit fields.

```sh
baseline=$(mktemp -d)/baseline
git worktree add --detach "$baseline" 8607dcb06d4d231c9360da96d0b25e8ac8fd2348
mkdir -p "$baseline/tools/arrow-ipc-zstd"
driver=tools/arrow-ipc-zstd/ArrowIpcZstdRead.lean
sed '/^  let \[path\] := args/,$d' "$driver" > "$baseline/$driver"
printf '  return 2\n' >> "$baseline/$driver"
cat >> "$baseline/lakefile.toml" <<'TOML'

[[lean_exe]]
name = "arrow_ipc_zstd_resource"
srcDir = "tools/arrow-ipc-zstd"
root = "ArrowIpcZstdRead"
TOML
(cd "$baseline" && lake build --wfail arrow_ipc_zstd_resource)
python3 -I scripts/arrow-ipc-zstd/check_resource.py /tmp/arrow-ipc-zstd-resource \
  --baseline "$baseline/.lake/build/bin/arrow_ipc_zstd_resource"
```

| Carrier | SHA-256 on the tested Linux wheel |
| --- | --- |
| PyArrow ZSTD | `3bd93c6505a02753e09e213f7b8dfaed54e33af2d3bc663d580e81322f4d2ac1` |
| PyArrow plain | `11495a02a010195088e5daf713e8631a9cde2e080d8b09f07daa41e2f70761ca` |
| Independent | `be55f2d7ef5dadd940a613d785a36dd896fc78031692b4bd319385ef9ae03590` |
| History work | `31a8f3b2185c4cb174aff71fbb9c6babf6566ed8abefd27de10030a9ae8740ef` |

[message]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs
[schema]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs
[defs]: ../../../Silmaril/Formats/Arrow/BodyCompression/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/BodyCompression/Thms.lean
[zstd]: ../formats/zstd-huffman-frame.md
[checked]: ../../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Defs.lean
[header]: ../../../Silmaril/Formats/Compression/Zstd/Defs.lean
[huffman]: ../../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Huffman/Defs.lean
[huffman-symbol]: ../../../Silmaril/Formats/Compression/Zstd/Huffman/SingleStream/Defs.lean
[seq-tables]: ../../../Silmaril/Formats/Compression/Zstd/SequenceTables/Defs.lean
[history]: ../../../Silmaril/Formats/Compression/Zstd/CheckedFrame/Rle/Defs.lean
[compressed]: ../../../Silmaril/Formats/Compression/Zstd/CompressedBlock/Defs.lean
[sequence]: ../../../Silmaril/Formats/Compression/Zstd/Sequence/Defs.lean
[array]: https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Init/Data/Array/Basic.lean#L1490-L1521
[runtime]: https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/runtime/object.cpp#L2827-L2875
[body]: ../../../Silmaril/Formats/Arrow/Body/Defs.lean
[metadata]: ../../../Silmaril/Formats/Arrow/Metadata/Defs.lean
[kbytes]: ../../../Silmaril/Prelude/Bytes/Defs.lean
[xxhash]: ../../../Silmaril/Formats/Compression/XxHash/Defs.lean
[xxproof]: ../../../Silmaril/Proofs/Formats/Compression/XxHash.lean
[audit]: ../../../scripts/arrow-ipc-zstd/Axioms.lean
[oracle]: ../../../scripts/arrow-ipc-zstd/check.py
[resource]: ../../../scripts/arrow-ipc-zstd/check_resource.py
