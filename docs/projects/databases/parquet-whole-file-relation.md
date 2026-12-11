# Fixed flat PLAIN Parquet whole-file relation

`Silmaril.Formats.Parquet.WholeFile.valid` is a fixed profile for a flat file
with exactly two selected leaves. The INT32 leaf must occupy physical schema
position 0 and the BYTE_ARRAY leaf position 1. Both use the existing codec-0
PLAIN admission. The relation is separate from unrestricted Parquet validity.

`openFileOrdered` rejects a swapped selection. `Derivation.ordered` and
`Derivation.orderedBindings` retain the order premise in every whole-file
witness. `Derivation.readAll` records complete ordered group decoding, while
`Derivation.groupWire` retains page, chunk, and physical slot evidence outside
the abstract table observation. `derivation_of_complete_read` derives the
row-group count from `List.Forall₂.length_eq`, derives each group witness from
`List.Forall₂.get` and `readGroup_wire`, and packages a checked ordered open,
complete reader result, and per-group wire witnesses into a
`WholeFile.Derivation`. `valid_of_complete_read` returns the declarative
`valid` judgment directly from those admissions and the complete reader.

The executable controls are in
[`WholeFile.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Tests.lean).
They check every row in both positive groups, including null and empty-byte
cells, reject a genuinely reversed physical schema with correctly typed
selectors, and retain a malformed referenced payload chunk as an exact read
failure.
Independent PyArrow 26.0.1 and Thrift 0.25.0 checks are in
[`scripts/parquet-int32-byte-array-group/Check.py`](../../../scripts/parquet-int32-byte-array-group/Check.py).
They compare exact ordered tables, page counts, and the malformed referenced
chunk. The malformed control is intentionally selected, so the relation does
not claim to erase a reachable physical error.

An independently generated reversed-schema control can be produced with the
pinned PyArrow producer using
[`GenerateReversed.py`](../../../scripts/parquet-int32-byte-array-group/GenerateReversed.py).
The checked-in control is checked byte-for-byte and by SHA-256
with [`CheckReversed.py`](../../../scripts/parquet-int32-byte-array-group/CheckReversed.py).
The normative clause inventory for extending this profile is tracked in
[`parquet-normative-coverage-inventory.md`](parquet-normative-coverage-inventory.md).

## Ordered leaf lists

[`WholeFile.Ordered.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Defs.lean)
removes the fixed `[INT32, BYTE_ARRAY]` width and order. The observed schema is
the file's complete flat leaf list in footer order. Each position is an INT32 or
a BYTE_ARRAY leaf, required or optional. A `Derivation` records five things:

- The checked snapshot of exactly the source bytes.
- A flat root whose children are exactly the leaves (`coverage`: no extra or
  missing leaf).
- A binding of position `i` to footer leaf `i` (`positions`: no projection or
  reordering).
- For every footer row group, aligned columns whose row count is the group's
  footer row count. Each leaf of each group has its own source-bound
  `FlatColumn.ColumnWire` chunk and page evidence.
- The observed rows: the groups' rows in footer order.

The page profile is unchanged: uncompressed codec-0 PLAIN pages decoded by the
existing callbacks.

[`Ordered.Thms`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Thms.lean)
proves the following:

- `schema_length` and `valid_schema_length`: the footer schema is the root plus
  one leaf per position.
- `leaf_at`: each position's footer name, physical type and nullability.
- `positions_injective`.
- `toRows_cell`: row order inside a group.
- `rowCount`: the observed row count is the sum of group row counts.
- `fixed_le`: `WholeFile.valid ≤ Ordered.valid`, so the old exact profile is
  the width-two instance. `MixedV1.ordered_valid_table` transports the fixture
  theorem without re-running its kernel proof.

### Reader

[`Ordered.Reader`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Reader/Defs.lean)
is the executable checker. Its steps:

- `openFile` checks the snapshot and requires a flat root whose children are
  exactly the leaves.
- It binds footer leaf `i` by its own name, kind and nullability, and requires
  the binding to resolve to ordinal `i`. A leaf of any other physical type or
  repetition is rejected (`unsupportedLeaf`), not skipped.
- `readGroup` reads every leaf chunk of a footer group with the existing PLAIN
  callbacks and checks each column against the footer row count.
- `readFile` reads every footer group in order.

`readFile_valid` proves that a successful read is admitted by
`Ordered.valid`. `readGroup_wire` exposes the per-leaf chunk evidence; each
`FlatColumn.readColumn` result is turned into a `ColumnWire` in the same footer
group.

[`Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Reader/Tests.lean)
contains the executable controls:

- The four-leaf interleaved `ordered-four-v1.parquet`: BYTE_ARRAY optional,
  INT32 required, BYTE_ARRAY required, INT32 optional. It has two row groups of
  3 and 2 rows. The test asserts the exact ordered schema and every row.
- The BYTE_ARRAY-first `reversed-plain-v1.parquet`: exact schema and rows.
- `mixed-v1.parquet`.
- Rejection of `ordered-int64-extra-v1.parquet` at its INT64 leaf.

The fixtures are generated by
[`Generate.py`](../../../scripts/parquet-ordered-leaves/Generate.py) with PyArrow
26.0.1. They are byte-reproducible, and
[`Check.py`](../../../scripts/parquet-ordered-leaves/Check.py) independently checks
their SHA-256, ordered physical schema, row groups, codec, encodings and rows.

### Kernel-checked four-leaf fixture

[`Ordered.Four.valid_expected`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Four/Thms.lean)
proves that the exact `ordered-four-v1.parquet` bytes have an admitted
observation whose ordered schema and row-major cells are exactly `expected`.
`expected` lists `label`, `count`, `note` and `delta`, with their kinds and
nullability, and all five rows. `valid_shape` restates width 4 and 5 rows. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/Ordered/Four.lean)
runs the unmodified ordered reader with `decide +kernel` and concludes through
`readFile_valid`. That makes it the reader's soundness theorem applied to the
fixture, not a guard.

The footer check's sibling-name `HashSet` is rewritten to the list reference
[`Footer.ListNames`](../../../Silmaril/Formats/Parquet/Footer/Validation/ListNames/Thms.lean).
`schemaLeavesWith_eq` proves that reference equal to the check for every
input. The module takes about 2 minutes of kernel time.

## Per-chunk codecs

[`WholeFile.Ordered.Codec.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Defs.lean)
extends the ordered relation. It leaves `Ordered.valid` and its reader
unchanged. For every footer row group and every leaf, the chunk is read under
the codec its own footer metadata declares: 0 (uncompressed) or 1 (raw Snappy).
So different leaves, and different groups, may mix codecs. The chunk evidence
is `FlatColumn.ColumnWireWith codec` together with `CheckedCallbackWire`. That
records `metadata.codec`, the exact chunk span and frames, each page's checksum
status, and the callback result on the exact framed body.

No Snappy decoder is duplicated:

- INT32 Snappy pages use the existing `FlatScan.Snappy.decodePage`.
- BYTE_ARRAY pages use the existing PLAIN callback, which passes the footer
  codec to `ScalarPage`.

`Codec.unsupported_codec_excluded` is the relation-level exclusion. For any
derivation, not only the reader's, every footer chunk of every observed leaf in
every footer group declares codec 0 or 1 (`derivation_codec`). So a chunk
declaring GZIP or any other codec at such a group and leaf rules out the
derivation. The GZIP fixture `#guard` tests only the reader's behaviour.

`Codec.ordered_le` and `Codec.fixed_le` show that the uncompressed ordered
relation and the fixed two-leaf profile are its codec-0 instances.

The [reader](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Reader/Defs.lean)
reuses `Ordered.openFile`. For each chunk it looks up the footer codec, rejects
any id other than 0 or 1 (`unsupportedCodec`), and reads the chunk with
`FlatColumn.readColumnFor` under that codec. `readColumnFor` checks the codec
again and verifies Snappy page checksums. `readFile_valid` proves the reader
sound, via the existing `FlatColumn.readColumnFor_checked_wire`.

[`Codec.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Reader/Tests.lean)
checks four things:

- The exact ordered schema and rows of `mixed-codecs-v1.parquet`: Snappy
  `label`, uncompressed `count`, Snappy `note`, Snappy `delta`, in two row
  groups.
- Each chunk's footer codec.
- That the uncompressed reader rejects the Snappy chunk.
- Rejection of a GZIP chunk with its footer codec id. The all-uncompressed
  fixture reads identically under both readers.

The fixtures are generated by
[`Generate.py`](../../../scripts/parquet-ordered-codecs/Generate.py) with PyArrow
26.0.1, byte-reproducibly. [`Check.py`](../../../scripts/parquet-ordered-codecs/Check.py)
independently checks their SHA-256, schema, per-chunk codecs, encodings and
rows.

[`Codec.Mixed.valid_expected`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Mixed/Thms.lean)
proves that the exact pinned `mixed-codecs-v1.parquet` bytes have an observation
admitted by `Codec.valid` whose ordered schema and all five rows are exactly
`expected`. `valid_shape` restates width 4 and 5 rows. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/Ordered/Codec/Mixed.lean)
works like `Ordered.Four`: it rewrites the footer check to the universally
equal `Footer.ListNames` reference with the source abstracted, then runs the
unmodified codec reader with `decide +kernel`, including raw Snappy
decompression of the `label`, `note` and `delta` chunks. It concludes through
`readFile_valid`.

The one Snappy-specific blocker was `Array.appendList`, used by literal
expansion. Its body is not exposed by the core module `Init.Data.Array.Basic`,
so the proof module imports it with `import all`. No decoder is changed or
duplicated. The module takes about 2 minutes of kernel time.

## Per-chunk ZSTD

[`WholeFile.Ordered.Zstd.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1 or 6 (ZSTD) for both INT32 and
BYTE_ARRAY leaves. `Ordered.Codec.valid` stays unchanged as the 0/1-only policy.
`ChunkCodec.base` embeds its codecs, and `Zstd.codec_le : Codec.valid ≤
Zstd.valid` proves the inclusion. `ordered_le` and `fixed_le` follow.

ZSTD pages reuse the existing proved codec-6 support:

- INT32 pages use `FlatColumn.Zstd.decodePage`.
- BYTE_ARRAY pages compose `FlatColumn.pageParameters`,
  `FlatColumn.Zstd.prepareFor 0`, `Plain.ByteArray.decode` and
  `FlatPage.reconstruct` (`decodeByteArrayZstd`). `decodeByteArrayZstd_sound`
  exposes the `prepareFor_sound` evidence.

Chunks are bound to their footer codec, extent, frames, page checksum status
and callback result by `FlatColumn.ColumnWireWith`. `derivation_codec` and
`unsupported_codec_excluded` restrict any derivation to codecs 0, 1 and 6.

The [reader](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Reader/Defs.lean)
dispatches on each chunk's footer codec through `readColumnFor`.
`readFile_valid` proves it sound.

The executable controls in
[`Zstd.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Reader/Tests.lean)
cover:

- the exact ordered schema and rows of `mixed-zstd-v1.parquet`: ZSTD `label`,
  ZSTD `count`, Snappy `note`, uncompressed `delta`, in two row groups;
- each chunk's codec;
- rejection by the 0/1 reader;
- GZIP rejection;
- agreement with the 0/1 reader on the Snappy fixture.

The fixture is generated by
[`Generate.py`](../../../scripts/parquet-ordered-zstd/Generate.py) with PyArrow
26.0.1, byte-reproducibly. [`Check.py`](../../../scripts/parquet-ordered-zstd/Check.py)
independently checks it.

GZIP was not chosen. `FlatColumn.CodecProfile` has no GZIP case, so
`readColumnFor` cannot admit codec-2 chunks. The only GZIP chunk walk
(`ByteArrayFallback.readBoundGroupWithCodec`) takes only optional BYTE_ARRAY
bindings, and `Plain.ByteArray.File.Limits.scalar` fixes the GZIP call budget
at 0. LZ4_RAW also lacks a `CodecProfile` case.

## Per-chunk LZ4_RAW

[`WholeFile.Ordered.Lz4Raw.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Lz4Raw/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1, 6 or 7 (LZ4_RAW) for both
INT32 and BYTE_ARRAY leaves. `Ordered.Zstd.valid` stays unchanged and embeds
through `ChunkCodec.base` (`Lz4Raw.zstd_le`). The earlier points follow.

LZ4_RAW chunks use the common column walk (`FlatColumn.CodecProfile.lz4Raw`)
and the common PLAIN page callback (`FlatColumn.Plain.decodePage`) for both
kinds, so no decompressor is duplicated. Every LZ4_RAW page records, besides
its callback evidence, the independently specified
[`PageBody.Holds`](parquet-page-body.md) relation for its exact framed body
under footer codec 7, and `PageBody.Fits`. `derivation_codec` and
`unsupported_codec_excluded` restrict any derivation to codecs 0, 1, 6 and 7.
`readFile_valid` proves the reader sound.

[`Lz4Raw.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Lz4Raw/Reader/Tests.lean)
checks the exact ordered schema and rows of `mixed-lz4raw-v1.parquet` (V1 data
pages) and `mixed-lz4raw-v2.parquet` (V2). In both files `label` and `count`
are LZ4_RAW, `note` is ZSTD and `delta` is Snappy. The tests also check each
chunk's codec, rejection by the ZSTD-point reader, GZIP rejection, and
agreement on the ZSTD fixture.
[`Generate.py`](../../../scripts/parquet-ordered-lz4raw/Generate.py) produces the
files byte-reproducibly with PyArrow 26.0.1.
[`Check.py`](../../../scripts/parquet-ordered-lz4raw/Check.py) checks them
independently, reading the footer codec ids from the raw Thrift footer.

## Per-chunk GZIP

[`WholeFile.Ordered.Gzip.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Gzip/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1, 2 (GZIP), 6 or 7 for both
INT32 and BYTE_ARRAY leaves. `Ordered.Lz4Raw.valid` stays unchanged and embeds
through `ChunkCodec.base` (`Gzip.lz4Raw_le`, under the default GZIP call
budget). The earlier points follow.

GZIP chunks use the common column walk (`FlatColumn.CodecProfile.gzip`) and the
common PLAIN callback for both kinds. The GZIP controller-call budget is the
explicit resource limit `gzipCalls`. The payload path decodes exactly one RFC
1952 member per page (`PageBody.decode_gzip_member`).

Every GZIP page records `PageBody.Holds` for its exact framed body under
codec 2. That is the declarative `ContainerSpec.GzipFile` relation (RFC 1952
over `DeflateSpec`), with the V1/V2 level and size handling. Each page also
records `PageBody.Fits`. `derivation_codec` and `unsupported_codec_excluded`
restrict any derivation to codecs 0, 1, 2, 6 and 7. `readFile_valid` proves
the reader sound.

[`Gzip.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Gzip/Reader/Tests.lean)
covers:

- the exact ordered schema and rows of `mixed-gzip-v1.parquet` (V1 pages) and
  `mixed-gzip-v2.parquet` (V2), where `label` and `count` are GZIP, `note` is
  ZSTD and `delta` is LZ4_RAW;
- each chunk's codec;
- rejection by the LZ4_RAW-point reader;
- the earlier `gzip-leaf-v1.parquet` control now reading to its exact table;
- agreement on the LZ4_RAW fixture.

[`Generate.py`](../../../scripts/parquet-ordered-gzip/Generate.py) produces the
files byte-reproducibly with PyArrow 26.0.1.
[`Check.py`](../../../scripts/parquet-ordered-gzip/Check.py) checks them
independently, reading the codec ids from the raw Thrift footer.

## Kernel-checked fixture

[`WholeFile.MixedV1`](../../../Silmaril/Formats/Parquet/WholeFile/MixedV1/Thms.lean)
proves `valid bytes table` for the exact checked-in
`data/parquet-mixed-row-window/mixed-v1.parquet` (1796 bytes, one row group).
`table` is `observation number text [rows]`, with the ordered optional
`number` INT32 and `text` BYTE_ARRAY leaves and all twelve rows written out.
`table_kinds` and `table_cells` restate the ordered schema and every cell.
These are the same values the executable PyArrow-agreement control checks.
The theorem is a kernel proof, not a `#guard`. It adds no axiom or oracle and
does not widen the fixed two-leaf ordered PLAIN profile.

The kernel cannot reduce `String.hash`, so it cannot evaluate the footer schema
check's sibling-name `Std.HashSet`. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/MixedV1.lean) proves
`Footer.schemaLeavesWith` equal, for all inputs, to a list-based reference. It
rewrites only that function and then runs the unmodified ordered reader on the
bytes with `decide +kernel`. That rewrite happens with the source abstracted,
so the kernel reduces the concrete bytes only once. The module takes about
2.5 minutes of kernel time.

Scoped build:

```sh
lake build --wfail \
  +Silmaril.Formats.Parquet.WholeFile.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Four.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.MixedV1.Thms
```

## The two-leaf PLAIN profile over a codec collection

[`WholeFile/CodecCollection`](../../../Silmaril/Formats/Parquet/WholeFile/CodecCollection/Defs.lean)
is additive. `valid`, `OrderedFlat` and the profile readers are unchanged.

- **Result.** `valid_pagesWith`: every page of both selected column chunks, in
  every row group of a `valid` file, is a codec-0 page body under
  `PageBody.HoldsWith t`. This holds for every collection `t` whose codec-0
  relation contains the identity (`ColumnPagesWith`).
  `valid_pagesWith_table` is the default `PageBody.table` case.
- **Strength.** This is soundness (a refinement), not an equivalence. No new
  validity relation is defined.
- **Obstacles to threading `t` into the relation itself.**
  - The profile is codec-0 only: `FlatColumn.ColumnWire` is
    `ColumnWireFor .uncompressed`.
  - Its page premises are reader-callback successes (`CallbackWire`), which
    expand the body and decode PLAIN values and levels in one step, with no
    declarative value relation to pair with `HoldsWith`.
  - `Derivation` is stated by reader success.

  Threading `t` would need a declarative page relation in the shared
  `FlatColumn` module, or a copy of the model.
- **Routing the reader.** Routing the existing reader through
  `PageBody.bodyWith` would change the INT32 and BYTE_ARRAY page callbacks,
  which interleave expansion with value decoding, so it is not done here.

### Expanded PLAIN INT32 pages (prerequisite)

[`FlatColumn/Expanded`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Defs.lean)
is the declarative page relation that the codec-collection bridge above lacked,
starting with one shape: flat REQUIRED V2 PLAIN INT32.

- **The relation.** `RequiredV2Int32 counts levels values slots` relates an
  already expanded page to its slots, with no reader in the relation. It keeps
  level counts, input sizes and value arity apart. The value region is
  `PlainInt32`: one 4-byte little-endian two's-complement word per value.
- **Laws.**
  - `plainInt32_iff_decode`: the existing PLAIN decoder agrees with the
    relation.
  - `check_iff`: the small post-expansion checker `checkRequiredV2Int32` is
    exact for the relation.
  - `values_length` and `required_unique`.
- **Not covered.** Optional columns, which need definition levels from
  `Hybrid.Wire`, are not covered yet.

#### Over a codec collection

[`FlatColumn/Expanded/Collection`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Collection/Defs.lean)
composes the codec framing (`PageBody.HoldsWith t`) with the expanded page
meaning (`RequiredV2Int32`).

- **Relation.** `RequiredV2PageWith t` contains no reader.
- **Readable form.** `readRequiredV2 C` runs `bodyWith C` and then the exact
  checker. `readRequiredV2_sound` proves its successes satisfy the relation.
- **Extents.** `extents`: the stored body has the declared compressed size, the
  declared uncompressed size is `4 · numValues`, and there are `numValues`
  slots.
- **Completeness.** Not claimed, because `Checked` has none.
- **Example.** `Collection/Examples` reads a GZIP (fixed-Huffman) page through
  the default `payload` in the kernel.

#### One column chunk

[`FlatColumn/Expanded/Chunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Defs.lean)
lifts the required V2 page relation to the framed pages of one column chunk.

- **Page metadata.** `pageMeta` projects sizes, V2 counts and `is_compressed`
  from each frame's header, for V2 PLAIN data pages only. Every other page kind
  or encoding is rejected, not filtered.
- **Relation.** `RequiredV2ChunkWith t` is `Page.Chain` framing inside the
  source, plus `Forall₂` of `RequiredV2PageWith t` over the frames' exact
  payloads, with the concatenated slots numbering the admitted rows.
- **Reader.** `readRequiredV2Chunk C` is the checked reader.
- **Laws.** `readRequiredV2Chunk_sound`, and `slots_counts`: the slots equal the
  admitted rows and the sum of the pages' declared values, and every page has
  `rows = numValues` and no nulls.
- **Fixture.** `Chunk/Examples` checks in the kernel a real 3-page PyArrow chunk
  (`data/parquet-required-v2-int32`, generated by
  `scripts/parquet-required-v2-int32/generate.py`) and rejects a wrong row count.

### Expanded optional PLAIN INT32 pages

[`FlatColumn/Expanded/Optional`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Defs.lean)
covers the flat OPTIONAL V2 shape. `OptionalV2Int32` relates the expanded page
to its slots, with no reader.

- **Level counts.** No repetition bytes, `rows = numValues`, and
  `numValues < 2^31`.
- **Definition levels.** A definition section of exactly `definitionBytes`
  bytes forms a `Hybrid.Wire 1 numValues` stream of levels at most 1.
- **Nulls and values.** `nulls` is the number of level-0 slots. The PLAIN
  region holds one value per level-1 slot and is consumed exactly.
- **Assembly.** `Assemble` fills the slots.
- **Laws.**
  - `checkOptional_iff`: the checker `checkOptionalV2Int32` is exact.
  - `optional_counts`: `numValues` slots, `nulls` absent slots, and
    `4 · (numValues − nulls)` PLAIN bytes.
  - `optional_unique`.
- **Fixture.** A kernel-checked mixed-null page, plus rejections of a wrong null
  count and of a trailing PLAIN byte.
- **Not covered.** Repetition and nesting, and chunk or file lifts.

#### Optional pages over a codec collection

[`FlatColumn/Expanded/Optional/Collection`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Collection/Defs.lean)
composes the codec framing (`PageBody.HoldsWith t`) with `OptionalV2Int32`.

- **Relation.** `OptionalV2PageWith t` contains no reader. The level prefix
  stays raw, and only the value suffix is a codec slice of `t`.
- **Readable form.** `readOptionalV2 C` runs `bodyWith C` and then the exact
  optional checker. `readOptionalV2_sound` proves its successes satisfy the
  relation.
- **Extents.** `optional_extents`: a raw prefix of `definitionBytes` bytes, a
  suffix of `compressed − definitionBytes` bytes,
  `uncompressed = definitionBytes + 4 · (numValues − nulls)`, `numValues` slots
  and `nulls` absent ones.
- **Example.** `Optional/Collection/Examples` reads, in the kernel, a GZIP page
  with mixed nulls through the default `payload`, and rejects a wrong declared
  expanded size.

#### Completeness of the optional page reader

[`PageBody/Collection/Complete`](../../../Silmaril/Formats/Parquet/PageBody/Collection/Complete/Defs.lean)
states completeness as a separate caller contract.

- **Contract.** `Checked.CompleteOn C admit`: every admitted `SliceWith t` pair
  is accepted.
- **Admission.** `BodyAdmits` names the one slice `bodyWith` decodes. For V2
  that is the suffix after the raw prefix, under `v2Codec`, which is
  UNCOMPRESSED when `is_compressed` is false.
- **Body completeness.** `bodyWith_complete` holds with no premise of reader
  success.
- **Default decoder.** `payload_completeOn`: `payload` is complete for
  UNCOMPRESSED and LZ4_RAW within its byte caps.
- **Optional page.** [`Optional/Collection/Complete`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Collection/Complete/Thms.lean)
  gives `readOptionalV2_complete` and the exact `readOptionalV2_iff`, plus
  `readOptionalV2_payload_iff` for pages within their limits with a codec-0 or
  codec-7 suffix. Its example derives the default reader's result for an
  `is_compressed = false` page in a GZIP column from the relation alone.
- **Not claimed.** Completeness for compressed GZIP, Snappy, ZSTD and legacy
  LZ4 suffixes.

#### Optional column chunks

[`Optional/Chunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Defs.lean)
lifts `OptionalV2PageWith` to one column chunk.

- **Relation.** `ChunkPages t … frames …` is stated for given frames, because
  the page layer has no declarative header-bytes relation. It requires
  `Page.Chain` framing in the source, pages related in order through their
  projected V2 PLAIN metadata, and the concatenated nullable slots numbering the
  admitted rows.
- **Laws.**
  - `read_sound` ties the relation to the frames `Page.readChunk` produced.
  - `read_complete`: given that framing outcome, a slice-decoder completeness
    contract and page admissions, every related chunk is read.
  - `chunk_counts`: rows = Σ values, absent slots = Σ nulls.
- **Example.** A kernel-only two-page example at the relation level.

#### Declarative V2 page header bytes

[`Page/Header/Wire`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Defs.lean)
relates serialized header bytes to a typed `Page.Header`. It does not use the
header reader, `Page.readChunk` or parser success.

- **Relation.** `HeaderV2Wire limits bytes header` holds when `bytes` is one
  Compact `PageHeader` struct (`FieldsWire`) within the traversal limits.
  Its fields must project to a data page V2 header under the checked
  projection's rules:
  - type code 3;
  - nonnegative `i32` sizes and counts;
  - optional `crc`;
  - only detail field 8 present;
  - `num_nulls, num_rows ≤ num_values`;
  - level bytes within both sizes;
  - equal sizes when uncompressed;
  - `is_compressed` defaulting to true.

  Unknown field IDs, such as `statistics`, are ignored as the reader skips them.
  Duplicated or mistyped fields are outside the relation.
- **Laws.**
  - `readHeaderPrefix_wire`: on `bytes ++ rest`, the checked reader returns
    `header` and consumes exactly `bytes`.
  - `HeaderV2Wire.unique`: a window starts with at most one related header.
- **Example.** The first page header of the required V2 GZIP fixture: 24
  actual bytes, including an empty `statistics` struct. It is related by
  construction, read back through the theorem and cross-checked by kernel
  evaluation.
- **Converse** ([`Converse/Thms`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Converse/Thms.lean)).
  - `readHeaderPrefix_converse`: when the reader returns a V2 header, and the
    window reaches no unsupported Compact field type
    (`ThriftCompact.Wire.ReachesUnsupported`), the consumed prefix is in
    `HeaderV2Wire` with that header.
  - `readHeaderPrefix_supported_iff`: on accepted V2 headers, the condition is
    also necessary.
  - The example shows a header with an `i8` field inside `statistics`. The
    reader accepts it, but it reaches an unsupported type, so it is not covered.
- **Not claimed.** Accepted headers that reach unsupported field types, and
  V1, dictionary or index headers.

#### Byte-bound V2 frame chains

[`Page/Header/Wire/Chain`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Chain/Defs.lean)
binds each frame's header span to the source bytes.

- **Relation.**
  - `WireFrame limits source chunk cursor frame` combines three conditions:
    - `Page.FrameWithin` spans;
    - `HeaderV2Wire` on the exact slice `[header.start, header.stop)` of the
      source, with the frame's typed header;
    - a header no longer than `limits.maxHeaderBytes`.
  - `WireChain` chains such frames contiguously.
  - `ChunkFrames` covers the whole chunk. It adds that the chunk lies in the
    source and that the frames fit `limits.maxPages`.
- **Laws.**
  - `readPage_wire`: `Page.readPage` returns the bound frame at its cursor.
  - `readChunk_wire`: `Page.readChunk` returns exactly the bound frames, in order.
  - `ChunkFrames.unique`: the source determines the frames.
  - `WireChain.toChain`: forgetting the header bytes leaves a `Page.Chain`.
  - All of these are directional: reader success does not imply the relation.
- **Example.** The whole required V2 GZIP fixture (226 bytes, from #9977's
  generator). Three actual 24-byte headers are bound in chunk `[4, 100)`, and
  `Page.readChunk` is checked both through the theorem and by kernel evaluation.

[`Optional/Chunk/Bytes`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Defs.lean)
lifts the optional chunk relation to bytes.

- **Relation.** `ChunkBytes … framing source chunk numRows slots` is
  `ChunkPages` over byte-bound frames, with no frames argument.
- **Laws.**
  - `read_complete_wire` and `read_complete_bytes` need a decoder completeness
    contract and page admissions. They have no premise of framing, page or
    chunk success.
  - `ChunkBytes.framed` gives the `Page.readChunk` outcome.
- **Example.** Two optional pages with real 21-byte Compact headers,
  `is_compressed` omitted, read through the default `payload` decoder.
- **Not claimed.** `read_sound` stays at the framing level: a successful read
  does not imply `ChunkBytes`. Binding the required chunk relation of #9977 is
  the remaining follow-up.

#### Converse along frame chains and optional chunks

- **Admission.**
  - `Page.HeaderWire.WindowAdmitted limits source chunk cursor`: the exact
    parser window `fileBytes source cursor (headerWindowStop …)` reaches no
    unsupported Compact field type.
  - `FramesAdmitted` applies it at every frame's header cursor.
  - Neither mentions `ChunkFrames`, `HeaderV2Wire` or `ChunkBytes`.
- **`chunkFrames_of_readChunk`.** Suppose `Page.readChunk` returns frames, all
  V2 data pages, whose windows are admitted. Then the frames satisfy
  `ChunkFrames`. The proof reuses `readPage_exactPrefix`, `readChunk_chain` and
  `readHeaderPrefix_converse`.
- **Optional chunks** (`Optional/Chunk/Bytes/Converse`). The assumptions differ
  by direction:
  - `read_sound_bytes`: a successful read plus `HeadersAdmitted` (the windows at
    the frames `Page.readChunk` returns) gives `ChunkBytes`. No decoder contract
    is needed.
  - `read_complete_bytes` (from #10050): `ChunkBytes` plus a decoder
    `CompleteOn` contract and `PagesAdmit` gives a successful read. No window
    admission is needed.
  - `read_iff_bytes`: under all three assumptions, the reader returns the slots
    exactly when `ChunkBytes` holds.
- **Examples.**
  - The serialized two-page optional chunk: `ChunkBytes` is recovered from the
    reader's result.
  - The same chunk with an `i8` field inside a first-page `statistics` struct.
    Kernel evaluation shows both readers accept it, but `HeadersAdmitted` is
    proved false for it.
