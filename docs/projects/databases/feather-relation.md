# Feather whole-file relations

`Silmaril.Formats.Feather.V2` defines a Feather-local relation from a checked
`KBytes` carrier to an abstract ordered table. `WholeWire` retains the footer
span and parsed footer, the embedded Schema message, the modern EOS marker,
the contiguous ordered footer blocks, each block's metadata and body bytes,
and the `BatchWire` observation for every batch. A relation therefore requires
all referenced bodies and all ordered observations. It does not use a selected
column, a footer-only admission, or a high-level reader result as the validity
judgment.

`AbstractTable` retains record-batch cuts. `FlatTable` is the default consumer
view with those cuts forgotten, and `flattenRel` gives the explicit existential
forgetful arrow from a valid batch-carrier table to its flattened rows. The
flattened view retains schema, nulls, order, multiplicity, and row count.

The exact EOS rule is the modern eight-byte EOS envelope immediately before the
footer. `BlocksFit` requires every indexed block to start at the previous
cursor, remain aligned, and end before that EOS. Configured metadata, body,
field, batch, row, and cell limits are part of the checked implementation
profile. The aggregate `Body.checkBudget` bound is an implementation guard on
materialization. It remains separate from the structural wire relation unless a
future fixed-limits theorem explicitly makes the two equivalent.

The first profile is the uncompressed flat signed Int32/Utf8 subset already
covered by the checked Arrow IPC V5 layers. It admits explicit nulls, empty
batches, and the file's aggregate row and cell budgets. `Body.BatchWire` keeps
validity bitmaps, offsets, payload extents, UTF-8 validity, and ordered row
transpose in the witness.

The normative pins are Arrow Columnar 1.5 and IPC V5 at commit
[`9e5d6978e9acf372cc989aaaf94e863fe8582c90`](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90),
the IPC file section in
[`Columnar.rst`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format),
and the FlatBuffers schemas
[`File.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
and
[`Schema.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs).
The Arrow IPC container requirements are the source of the V2 wire judgment.
PyArrow's convenience writer and reader behavior remain separate producer and
implementation evidence.

The existing pinned uncompressed PyArrow IPC file fixtures provide the first
independent byte evidence. Their hashes and regeneration contract are recorded
in [`file-fixtures.json`](../../../tests/formats/arrow-ipc/file-fixtures.json) and
[`file_fixture.py`](../../../tests/formats/arrow-ipc/file_fixture.py). A dedicated
PyArrow `feather.write_feather` fixture is tracked at
[`flat-uncompressed.feather`](../../../tests/formats/feather-v2/flat-uncompressed.feather)
with its exact hash in [`manifest.json`](../../../tests/formats/feather-v2/manifest.json)
and an independent generator and reader check in
[`scripts/feather-v2-oracle/check.py`](../../../scripts/feather-v2-oracle/check.py).
The kernel proves `FileReader.readRows {} feather` equal to the exact
expected ordered fields, batches and cells (`V2.feather_readRows`), and from
it `Rel {} feather expected` by reader soundness (`V2.feather_rel`). A
`#guard` test mutates a referenced UTF-8 payload byte at offset 448, and the
mutated file is rejected.
The uncompressed profile does not claim nested layouts,
dictionary blocks, legacy framing, BUFFER/LZ4_FRAME, or BUFFER/ZSTD.

[`Feather.V2.Lz4`](../../../Silmaril/Formats/Feather/V2/Lz4/Defs.lean) is a
separate BUFFER/LZ4_FRAME point over the same `AbstractTable` carrier, also
for flat signed `Int32` and `Utf8`. The uncompressed point and its
`codecAllowed` policy are unchanged. Its `WholeWire` reuses the outer footer,
Schema, block and EOS witnesses. For each block it requires:

* the RecordBatch metadata read by `readLz4Metadata`, which requires the
  message's own `BodyCompression` table to name LZ4_FRAME and BUFFER;
* the exact body bytes;
* `Lz4Frame.BodyWire` over the original descriptors. Each buffer's signed
  length word selects one of three cases: an empty buffer, the explicitly
  admitted `-1` passthrough of the remaining bytes, or a declared size whose
  payload is one LZ4 frame satisfying the declarative
  `Compression.Lz4Frame.Wire` decompression witness. That witness covers at
  most one data block, with no dictionary ID;
* the typed columns over the expanded buffers, and their transposed rows.

The point excludes ZSTD, multi-block or linked frames, schema features and
dictionaries. The checker `Lz4.readFile` is proved sound for `Rel`
([`Lz4/Thms.lean`](../../../Silmaril/Formats/Feather/V2/Lz4/Thms.lean)).
[`Lz4/Shared.lean`](../../../Silmaril/Formats/Feather/V2/Lz4/Shared.lean) exposes
the point over the shared octet carrier, with its default row view.

The pinned fixture
[`flat-lz4.feather`](../../../tests/formats/feather-v2/flat-lz4.feather) comes
from PyArrow 26.0.1 `write_feather(..., version=2, compression="lz4")` and
holds the uncompressed fixture's table. Its hash is in the manifest.
`scripts/feather-v2-oracle/check.py` expands all five body buffers with
`pyarrow.Codec("lz4")` and compares each with the in-memory column buffer. Two
of the five frames hold a compressed LZ4 block; the other three hold stored
blocks. No buffer uses `-1`.
[`Lz4/Examples.lean`](../../../Silmaril/Formats/Feather/V2/Lz4/Examples.lean)
proves `readFile {} feather = .ok expected` in the kernel, and from it
`Rel {} feather expected`. It also proves that the checker rejects a
corrupted frame magic in the referenced `text` data buffer with a typed codec
error. That rejection is a theorem about the checker; without a completeness
theorem it is not a theorem that the file lies outside `Rel`. A corrupted
compressed token is a `#guard` test.

The `-1` passthrough has its own fixture,
[`flat-lz4-passthrough.feather`](../../../tests/formats/feather-v2/flat-lz4-passthrough.feather).
It was written by the upstream arrow-rs 60.2.0 IPC FileWriter
([`arrow-rs-writer`](../../../scripts/feather-v2-oracle/arrow-rs-writer)), which
stores a buffer behind `-1` when its LZ4 frame would be larger. In its single
record, descriptors 0–3 use `-1`, and descriptor 4, the 122-byte `text` data,
is a compressed LZ4 frame. [`passthrough.py`](../../../scripts/feather-v2-oracle/passthrough.py)
checks the file with PyArrow: PyArrow reopens it as the expected table, and
each buffer matches the in-memory column buffer.
[`Lz4/PassthroughExamples.lean`](../../../Silmaril/Formats/Feather/V2/Lz4/PassthroughExamples.lean)
proves in the kernel:

* `Lz4.Rel {} feather expected` with the exact table;
* every whole-file witness indexes that one block;
* in every record witness for that block, descriptors 0–3 take the
  passthrough branch and descriptor 4 the compressed branch.

[`Feather.V2.Zstd`](../../../Silmaril/Formats/Feather/V2/Zstd/Defs.lean) is the
BUFFER/ZSTD point over the same carrier, again for flat signed `Int32` and
`Utf8`. It shares the outer witnesses. For each block it requires the existing
`BodyCompression.BatchWire` over three byte strings: the file's own Schema
message, the exact record metadata slice and the exact body slice. That
witness requires:

* the record's `BodyCompression` table to name ZSTD and BUFFER;
* the original descriptor layout;
* for every buffer, an empty descriptor, the explicitly admitted `-1`
  passthrough, or the declarative Zstd frame witness `Huffman.FrameWire`;
* the typed columns.

The rows are the transpose of the columns. `Zstd.readFile` is proved sound for
`Rel`, and
[`Zstd/Shared.lean`](../../../Silmaril/Formats/Feather/V2/Zstd/Shared.lean)
exposes the point over the shared octet carrier.

The fixture
[`flat-zstd.feather`](../../../tests/formats/feather-v2/flat-zstd.feather) comes
from PyArrow 26.0.1 `compression="zstd"` and holds the same table. The oracle
script expands all five buffers with `pyarrow.Codec("zstd")`. Descriptor 3,
the `text` offsets buffer, is a frame whose only block is compressed (type 2).
The other four frames hold raw blocks, and no buffer uses `-1`. The kernel
proves the record metadata reading and the compressed block header of
descriptor 3 ([`Zstd/Examples.lean`](../../../Silmaril/Formats/Feather/V2/Zstd/Examples.lean)).
The kernel proves `Rel {} feather expected` with the exact ordered table
(`Zstd.Examples.feather_rel`). It builds an explicit `WholeWire`, each part of
which is a kernel-evaluated reader step with its soundness theorem; descriptor
3's compressed block is one of those steps. Kernel evaluation of compressed
blocks depends on the structural FSE placement sort (`FseTable.sortByState`,
`@[csimp]`-equal to the merge sort). The kernel also evaluates the checker run
itself: `Zstd.Examples.feather_read` proves that `readFile {} feather` returns
the expected table. The Schema name-byte loop in `readBatch`
(`Std.Range.forIn'`) reduces once its body is exposed with
`import all Init.Data.Range.Basic`; the earlier gap was this missing
exposure, not well-founded recursion. The kernel also proves that the checker
rejects the corrupted sequence byte and the corrupted frame magic at
descriptor 3 (`corruptSequence_rejected`, `corruptMagic_rejected`). These are
checker results only. Without a completeness theorem they are not exclusions
from `Rel`.

[`Feather.V2.Mixed`](../../../Silmaril/Formats/Feather/V2/Mixed/Defs.lean) is the
per-record codec policy. Arrow names the body compression in each RecordBatch
message, so `Mixed.WholeWire limits input table codecs` lets block `i` satisfy
the record witness of `codecs[i]`: uncompressed, LZ4_FRAME or ZSTD. The outer
witnesses are unchanged. `RelWith allowed` restricts the codec list, and `Rel`
admits all three codecs.

This relation differs from `HomogeneousJoin`, the union of the three
single-codec points. `Mixed/Thms.lean` proves `HomogeneousJoin ≤ Rel`, and
proves that a mixed witness with one repeated codec is a witness of that
single point. The fixture
[`mixed-lz4-uncompressed.feather`](../../../tests/formats/feather-v2/mixed-lz4-uncompressed.feather)
is built by [`mixed.py`](../../../scripts/feather-v2-oracle/mixed.py), because
PyArrow chooses one codec per writer. The script splices whole PyArrow
messages, rewrites only the footer Block structs, and checks that PyArrow
reopens the file as the original table.
[`Mixed/Examples.lean`](../../../Silmaril/Formats/Feather/V2/Mixed/Examples.lean)
proves in the kernel that this file is in `Rel` with codecs
`[lz4Frame, uncompressed]`, and that no table puts it in `HomogeneousJoin`:

* record 0 fails the uncompressed and Zstd record witnesses;
* record 1 fails the LZ4 witness.

So the per-record relation is strictly larger than the join. Every mixed witness of that fixture, for any table, gives its second block
the codec `uncompressed`: record 1 fails both the LZ4 and the Zstd metadata
readers. So any `RelWith` policy that denies `uncompressed` excludes the
fixture, and a policy that denies only ZSTD admits it.

V2 compression and dictionary profiles remain separate policy points. Existing
Arrow modules already expose exact LZ4_FRAME and ZSTD buffer relations and
dictionary file relations. Their Feather composition must retain codec use per
file and reject a corrupted referenced payload or footer before adding a
positive relation. Broad codec allowlists and native reader acceptance are not
valid completeness evidence.

Feather V1 is represented by the distinct
[`Silmaril.Formats.Feather.V1.Defs`](../../../Silmaril/Formats/Feather/V1/Defs.lean)
dialect and an explicit evidence record for its legacy IDL, reference revision,
and fixture hash. The current structural slice exposes a bounded `FEA1`
framing judgment with a checked metadata span, positive metadata length,
disjoint length trailer, and exact metadata bytes. The declarative relation
[`Metadata.MetadataAt`](../../../Silmaril/Formats/Feather/V1/Metadata/Defs.lean)
relates those bytes to the legacy `CTable`, `Column` and `PrimitiveArray` AST.
It is composed from the FlatBuffers witnesses in
[`FlatBuffers/Defs.lean`](../../../Silmaril/Formats/Feather/V1/FlatBuffers/Defs.lean):
root and element `uoffset`s, tables with a signed-`soffset` vtable, field
slots, non-negative signed scalars, strings, and the column vector in order.
Both Column union slots must be absent, and only the admitted type and
encoding codes and metadata version 2 are accepted. `readTableMetadata`
succeeds exactly on this relation
([`Metadata/Thms.lean`](../../../Silmaril/Formats/Feather/V1/Metadata/Thms.lean)). Arrow 0.16.0's legacy FEA1 writer emits CTable
metadata version 2. That metadata version is separate from the IPC Feather V2
container.

[`Feather.V1.Int32`](../../../Silmaril/Formats/Feather/V1/Int32/Defs.lean) is the
first physical profile: null-free PLAIN `int32` columns in the writer's
canonical layout. `Wire` is a compositional relation over the input bytes. It
requires zero header padding and at least one column. Each column must be
`int32`/PLAIN with null count 0 and `length = num_rows`. Its buffer starts at
the 8-byte aligned contiguous cursor from offset 8, with
`total_bytes = paddedLength (4 * num_rows)` and zero padding. The last buffer
ends exactly at the metadata start. Values are little-endian two's-complement
words read from those ranges, and rows are their transpose. The checker
`readPlainInt32` confirms each buffer's bound before it reads that column's
values (earlier columns have already been read). Its
soundness and completeness for `Wire` are proved in
[`Int32/Thms.lean`](../../../Silmaril/Formats/Feather/V1/Int32/Thms.lean). `Wire`
binds the metadata through `MetadataAt`, not through a parser result. The PyArrow 26.0.1 fixture
[`two-int32.feather`](../../../tests/formats/feather-v1/two-int32.feather) has
kernel-checked rows `[[1, 3], [2, 4]]`, an explicit `MetadataAt` witness, and
an explicit `Wire` built component by component. A sign-byte mutation reads as
`-2147483647`. Typed rejections cover header padding, a `utf8` column, a
misplaced buffer, a buffer overrunning the metadata, and corrupt metadata
([guards](../../../Silmaril/Formats/Feather/V1/Int32/Examples.lean)). The profile
rejects `utf8` and dictionary columns, validity bitmaps (nonzero null count),
zero-column tables and non-canonical layouts. Arrow's own reader accepts some
of those layouts.
The IDL and reference reader are pinned to Apache
Arrow 0.16.0 commit
[`05b0e4d30b8d6d09b071d7393d1c592573eabc6b`](https://github.com/apache/arrow/tree/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc)
with the legacy schema in
[`feather.fbs`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.fbs)
and the reader and writer behavior in
[`feather.cc`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.cc).
V1 is not inferred from V2 and is not silently treated as an unsupported V2
file.

## Feather V2 widened carrier

Every Feather V2 point reads into one carrier, `AbstractTable`. Its fields and
cells use Arrow's closed flat enumerations:

* `FieldType` is `int32 | utf8`;
* `Value` is `int32 | utf8`.

The flat schema reader, layout, body relation, column reader and every record
codec depend on them, so adding a flat type such as signed Int64 is not a
local change. `Feather/V2/Wide` adds a wider carrier next to the existing one
and leaves every existing definition and reader unchanged:

* `Wide.Table` and `Wide.FlatTable` over `Wide.Field` and `Wide.Row`. These
  add `int64` (an `Int64` cell) to the field types and cells;
* `widen`, an injective embedding of `AbstractTable` (`widen_injective`).
  Its partial inverse `narrow?` is defined exactly on tables without `int64`
  (`narrow?_widen`, `widen_of_narrow?`), and `widen` commutes with
  `flatten` (`flatten_widen`);
* `Wide.Rel rel`, any existing relation transported (`Rel.iff`). It stays
  functional (`Rel.unique`, `mixed_unique`);
* `Wide.readFileWith`, the codec-parametric checked reader with its table
  widened. It succeeds exactly when `Mixed.readFileWith` does
  (`readFileWith_eq`). Soundness and completeness transport
  (`readFileWith_sound`, `readFileWith_complete`,
  `readFileWith_standard_complete`), and the mixed fixture reads through it
  (`Wide.Examples.mixed_readFileWith`).

Scope: no relation or reader produces an `int64` cell yet. Every table read or
related here narrows (`readFileWith_narrow`). No second file reader is added.

The next lift is an Int64 flat column:

1. schema admission of the signed Int type with bit width 64 into
   `Wide.Field`. The flat `primitiveFieldType` admits width 32 only;
2. an Int64 body column relation and checked reader: a validity bitmap and
   8-byte little-endian values, two buffers, over the Int32 body and
   descriptor layout;
3. record codecs over `Wide.Row`, with the existing ones embedded by `widen`;
4. `Wide.WholeWireWith` and the collection reader over those codecs. They
   would replace the transported forms, with these as the `int64`-free case.

Remaining holes are other flat fixed-width types (boolean, floats,
temporal) and wide uniqueness of `Wide.WholeWireWith` beyond the
transported `Rel`.

## Version lattice

[`Feather.Lattice`](../../../Silmaril/Formats/Feather/Lattice/Defs.lean) puts the V1
and V2 points on one ordered table carrier, `V2.FlatTable`. That carrier is the
existing V2 default row view; no rival carrier is introduced. The points are:

* `V1Point`: the V1 CATEGORY profile. Columns are nullable PLAIN
  `int32`/`utf8`, or CATEGORY with `int32` indices and `utf8` levels projected
  to `utf8`;
* `V1PlainPoint`: the V1 nullable PLAIN `int32`/`utf8` profile. Every PLAIN
  witness is a CATEGORY witness with every column of kind `plain`, for the same
  metadata and table (`plain_le_v1`);
* `V1Int32Point`: the earlier V1 INT32 profile, carried to the table by
  `v1Table`. Each column becomes an Arrow `int32` field with
  `nullable := true`, and each value a present cell. Every INT32 witness is a
  nullable PLAIN witness for the same metadata and the adapted table
  (`int32_le_plain`), so `V1Int32Point ≤ V1PlainPoint ≤ V1Point`;
* `V2Point`: the per-record codec policy, with record cuts forgotten. It
  contains the uncompressed, LZ4_FRAME and ZSTD points;
* `V2HomogeneousPoint`: the union of the three single-codec points;
* `EitherPoint`: `V1Point ∨ V2Point`.

[`Lattice/Thms.lean`](../../../Silmaril/Formats/Feather/Lattice/Thms.lean) derives
the leading magics from the wire judgments: `FEA1` from `LegacyFraming.header`,
and `ARROW1` from the V2 footer-span check. It then proves:

* the magics are disjoint, so no byte string is in both version points;
* restricting `EitherPoint` to either magic gives that version's point;
* `V2HomogeneousPoint ≤ V2Point`.

[`Lattice/Shared.lean`](../../../Silmaril/Formats/Feather/Lattice/Shared.lean)
states the same points and laws as `FormatRelation` values over
`Silmaril.Formats.Bytes`: `eitherRelation = v1Relation ⊔ v2Relation`,
`eitherRelation ⊓ v1Magic = v1Relation`, `eitherRelation ⊓ v2Magic = v2Relation`,
mutual exclusion of the two version points, and
`v2HomogeneousRelation ≤ v2Relation`.

Kernel examples in
[`Lattice/Examples.lean`](../../../Silmaril/Formats/Feather/Lattice/Examples.lean)
use both injections. The PyArrow V1 INT32 fixture, through the subprofile, the
V1 nullable fixture and the PyArrow V2 LZ4 fixture all enter the union. The V1
nullable fixture and the V2 LZ4 fixture relate to the same ordered table, a
fact about those two files only, and `Shared.lean` places the uncompressed V2 fixture
in `v2Relation`. The mixed fixture is in `V2Point`, but for every table it is
outside `V2HomogeneousPoint`.

Three sets of files need to be kept apart, and these points are none of them
in full:

* the **writable subset**: what reference writers emit. The pinned fixtures
  come from PyArrow 26.0.1 and arrow-rs 60.2.0;
* **spec-conforming** files, under the pinned Arrow 0.16.0 `feather.fbs` for V1
  and Arrow Columnar 1.5 / IPC V5 for V2;
* **legacy acceptance**: files that readers accept beyond the spec. One example
  is the loose V1 `total_bytes` that Arrow's reader tolerates.

The current points admit only bounded profiles of spec-conforming files. They
do not model legacy acceptance. V2 version numbers are container and metadata
facts of the IPC format (MetadataVersion V5); they are not the V1 CTable
`version = 2`.
## Feather V1 nullable PLAIN profile

[`Feather.V1.Plain`](../../../Silmaril/Formats/Feather/V1/Plain/Defs.lean)
relates framed `FEA1` files to the shared `V2.FlatTable` carrier. Columns are
PLAIN `int32` or `utf8`, with or without nulls, in the Arrow 0.16.0 writer
layout:

* a validity bitmap of `paddedLength ((length + 7) / 8)` bytes, least
  significant bit first, present exactly when `null_count > 0`. `null_count`
  must equal the number of null slots;
* `int32` values in `paddedLength (4 * length)` bytes;
* `utf8` offsets in `paddedLength (4 * (length + 1))` bytes. They start at 0,
  never decrease, and stay below 2^31. The data follows in
  `paddedLength lastOffset` bytes, and every valid slot must hold valid UTF-8;
* `total_bytes` equal to the sum of the padded parts, and buffers contiguous
  from offset 8 up to the metadata.

The metadata is bound through `Metadata.MetadataAt`. `readPlain` is proved
sound. The PyArrow 26.0.1 `version=1` fixture
[`nullable-int32-utf8.feather`](../../../tests/formats/feather-v1/nullable-int32-utf8.feather)
holds the same table as the V2 fixtures, and the kernel proves it reads as
exactly that table ([`Plain/Examples.lean`](../../../Silmaril/Formats/Feather/V1/Plain/Examples.lean)).
[`scripts/feather-v1-oracle/nullable.py`](../../../scripts/feather-v1-oracle/nullable.py)
regenerates the file and checks that PyArrow reopens it. The profile does not
constrain padding bytes. It does not admit dictionary encoding or other types,
and it has no completeness theorem yet.

## Feather V1 CATEGORY profile

[`Feather.V1.Category`](../../../Silmaril/Formats/Feather/V1/Category/Defs.lean)
extends the nullable PLAIN profile with CATEGORY columns. It is pinned to the
Arrow 0.16.0 `feather.fbs` (`union TypeMetadata`, `table CategoryMetadata
{ levels: PrimitiveArray; ordered: bool = false; }`) and to `feather.cc`. That
writer emits the dictionary indices as the column's values and the levels
directly after them.

* **Metadata:** `MetadataAt framing table kinds` records each column's `Kind`.
  A column has kind `plain` when its union tag is `NONE`, either elided (the
  FlatBuffers default) or stored as 0, and its union value slot is absent. It
  has kind `category ⟨levels, ordered⟩` when the tag is 1 and the value is a
  `CategoryMetadata` table whose `ordered` byte is 0 or 1. No other tag has a
  witness. `none_tag_with_value` and `category_tag_without_value` prove that a
  tag and a value that disagree fit no kind.
* **Physical layout:** CATEGORY indices are nullable signed integers: `INT8`,
  `INT16`, `INT32` or `INT64`, with width `w` and `paddedLength (w * length)`
  value bytes. Each valid index is non-negative (below `2^(8w-1)`) and below
  the number of levels. The levels are a null-free
  `utf8` array starting at the indices' end, and the column occupies both
  arrays.
* **Table view:** each valid slot projects to its level string, each null slot
  to `none`, and the field is a nullable `utf8` field. The `ordered` flag and
  the levels array stay in the relation's `kinds` index; the table view does
  not show them.

`readMetadata` and `readFile` are proved sound. `readMetadata` is also
complete (`readMetadata_complete`, `readMetadata_ok_iff`). So for a fixed
framing, `MetadataAt` determines the table and the per-column kinds
(`MetadataAt.unique`). Two framings of the same bytes agree on the metadata
position, length and contents (`Metadata.LegacyFraming.layout_unique`).
The FlatBuffers and metadata readers depend only on the contents of
well-formed `KBytes` (`FlatBuffersCongr`, `CategoryCongr`, built on
`KBytes.readLE_congr`, `len_eq_of_equiv` and `slice_congr`). So two framings
of the same input give the same reading (`Category.readMetadata_framing`), and
the input bytes alone determine the table and kinds
(`Category.MetadataAt.unique_input`, and `Metadata.MetadataAt.unique_input` for
the elided-tag relation). This is uniqueness of the outputs. Two framings
need not be equal as trees.

The PyArrow 26.0.1 fixture
[`category-utf8.feather`](../../../tests/formats/feather-v1/category-utf8.feather)
has a kernel-checked witness with exactly
`kinds = [category ⟨utf8 levels at 40, length 3, 32 bytes⟩, ordered = false]`
and the projected table. The metadata relation also reads the temporal union
members (tags 2–4, `Kind.temporal`), but the profile's column relation admits
no temporal column (`V1.Physical` does). A tag-2 mutation of this fixture,
whose union value is still a `CategoryMetadata` table, is rejected as
malformed metadata. Tag 5 is rejected with a typed error, and `UnionWire` has
no case for it. Both are statements about the checker.

A second fixture,
[`category-widths.feather`](../../../tests/formats/feather-v1/category-widths.feather),
has `INT8` and `INT64` index columns, the second one ordered. Its kernel
witness fixes both index types and the exact kinds, including
`ordered = true` (`Category/WidthsExamples.lean`). The V1 dialect now models
the `INT8`, `INT16` and `INT64` type codes. The PLAIN profiles still admit only
`int32` and `utf8` columns (`Plain.admitted`), because the shared carrier has
no cells for the other widths.

Not admitted: unsigned index types (`UINT8`–`UINT64`, which the IDL defines),
level types other than `utf8`, null levels, other placements, and timestamp,
date and time columns. Their metadata is read, and `V1.Physical` relates them.

The explicit `NONE` case has its own fixture,
[`explicit-none.feather`](../../../tests/formats/feather-v1/explicit-none.feather).
[`explicit_none.py`](../../../scripts/feather-v1-oracle/explicit_none.py) builds
it with the reference `flatbuffers` Python builder and `ForceDefaults(True)`,
reusing the column data of `two-int32.feather`. PyArrow 26.0.1 reopens it as
the original table. The kernel proves it is in this relation with kinds
`[plain, plain]`. The narrower PLAIN and INT32 subprofiles still use the
elided-only metadata relation `Metadata.MetadataAt`, and the kernel proves
this file has no witness there (`not_plainMetadata`). The version lattice's
`V1Point` is the CATEGORY-capable profile, and the CATEGORY and explicit-`NONE`
fixtures enter `EitherPoint` with their projected tables.

## Feather V1 fixed-width columns (physical layer)

[`Feather.V1.Fixed`](../../../Silmaril/Formats/Feather/V1/Fixed/Defs.lean) relates
framed `FEA1` files to their physical columns. It does not use a table
carrier. It admits PLAIN columns of the `feather.fbs` types `INT8`–`INT64`
(codes 1–4) and `UINT8`–`UINT64` (codes 5–8), which the V1 dialect now models.
For width `w`:

* a validity bitmap exactly when `null_count > 0`, and `null_count` equal to
  the null slots;
* `paddedLength (w * length)` bytes of values, with value `i` read as the `w`
  little-endian bytes at `w * i`;
* `total_bytes` equal to the bitmap plus the padded values, and buffers
  contiguous up to the metadata.

Valid slots become Lean's own `Int8`–`Int64` or `UInt8`–`UInt64`, built with
`ofNat`, so signed types are two's complement.

The same layer covers `FLOAT` (9), `DOUBLE` (10) and `BOOL` (0). `BOOL` is
the FlatBuffers default type code, so the type field may be elided.

* `FLOAT` and `DOUBLE` values keep their exact IEEE 754 bit pattern as a
  `UInt32` or `UInt64`, so NaN payloads and `-0.0` are not normalized.
  `Float32.ofBits` and `Float.ofBits` view them as Lean floats.
* `BOOL` values are bit-packed. A values bitmap of
  `paddedLength ((length + 7) / 8)` bytes follows the validity bitmap, and is
  kept separate from it. Value bits of null slots are not constrained.

The PyArrow fixture
[`bool-float.feather`](../../../tests/formats/feather-v1/bool-float.feather) has
a kernel-checked physical witness. It covers a nullable `BOOL`, and `FLOAT` and
`DOUBLE` columns holding `-0.0`, NaNs with payloads and the infinities
([`Fixed/BoolFloatExamples.lean`](../../../Silmaril/Formats/Feather/V1/Fixed/BoolFloatExamples.lean)). `readFile` is proved sound. The
kernel proves the PyArrow 26.0.1 fixture
[`fixed-width.feather`](../../../tests/formats/feather-v1/fixed-width.feather)
yields exactly its seven columns, including each type's minimum and maximum,
with nulls in place.

The cross-format carrier sits behind `Scalar.toArrowValue`, which maps only
`int32` today. `int32_adapter` proves that for `int32` columns it agrees with
the nullable PLAIN profile's cells. These columns are not in the version
lattice: the shared carrier has no cells for the other widths. Padding bytes
and the explicit `NONE` tag are not constrained or admitted here.

## Feather V1 variable-width columns (physical layer)

[`V1/Binary/Defs.lean`](../../../Silmaril/Formats/Feather/V1/Binary/Defs.lean)
relates framed `FEA1` files whose columns are all PLAIN variable-width columns
to physical columns of raw bytes, with no table carrier. The types are `UTF8`
(11), `BINARY` (12), `LARGE_UTF8` (17) and `LARGE_BINARY` (18). Arrow 0.16.0's
`feather.cc` writes all four with one template, `WriteBinaryArray`, at the
array's offset type, and `LoadValues` reads them in two branches:
`is_binary_like` with `int32_t` offsets and `is_large_binary_like` with
`int64_t` offsets. The layer is indexed the same way by `offsetWidth` (4 or 8)
and shares `V1.Plain`'s layout through `Plain.offsetWordAt`, `dataStartAt` and
`variableBytes`. `Plain.offsetAt` and `dataStartOf` are their width-4
instances, so the 32-bit profiles are unchanged.

* There is an optional validity bitmap, then `length + 1` offsets of `w`
  bytes, then the data, each padded to 8 bytes.
* Offsets start at 0 and never decrease. They are signed in the source, so
  they must stay below `2^(8w - 1)`. They are read at full width: a 64-bit
  offset is never truncated to 32 bits.
* A valid slot holds exactly the bytes between its offsets. `BINARY` and
  `LARGE_BINARY` are not checked for UTF-8, so invalid sequences and NUL bytes
  are kept. `UTF8` and `LARGE_UTF8` slots must decode with `String.fromUTF8?`.
  An empty value differs from a null only in the bitmap.

The 64-bit offsets do not remove the container's 32-bit limits. The metadata
length trailer is a `uint32` (`feather.cc` reads and writes it as
`uint32_t`), and the metadata is a FlatBuffer with 32-bit `uoffset`s. The
column fields `offset`, `length`, `null_count` and `total_bytes` are `long`.
They are read as non-negative 64-bit values, so column data may extend past
4 GiB.

The kernel proves that three PyArrow 26.0.1 fixtures yield exactly their
columns
([`Binary/Examples.lean`](../../../Silmaril/Formats/Feather/V1/Binary/Examples.lean),
[`Binary/LargeExamples.lean`](../../../Silmaril/Formats/Feather/V1/Binary/LargeExamples.lean)):

* [`binary.feather`](../../../tests/formats/feather-v1/binary.feather) and
  [`large-binary.feather`](../../../tests/formats/feather-v1/large-binary.feather)
  hold `ff fe`, the empty value, a null, `61 00 62` and `c3 a9`;
* [`large-utf8.feather`](../../../tests/formats/feather-v1/large-utf8.feather)
  holds `""`, a null, `"a\u0000b"`, `"é"` and `"xyz"`.

`readFile` is proved sound. One-byte mutations of the 64-bit fixtures test
offsets without large allocations:

* A negative offset 1 (`2 + 2^63`) is rejected (`negative_rejected`) and has
  no witness (`negative_excluded`).
* A last offset of `7 + 2^32`, whose low 32 bits are the original 7, fails
  `total_bytes` (`wideLast_rejected`, `wideLast_excluded`).
* A middle offset of `2 + 2^32` breaks monotonicity (`wideMiddle_rejected`).
* An invalid UTF-8 byte in a `LARGE_UTF8` slot is rejected
  (`invalidText_rejected`).

The adapter boundary is `utf8_adapter`: a `utf8` cell of the nullable PLAIN
profile is the byte cell at the same offsets, decoded by `String.fromUTF8?`.
`of_utf8` shows that the PLAIN `utf8` obligations imply this layer's offset
and text obligations.

Not covered here:

* files that mix variable-width and fixed-width columns (see the next
  section);
* padding bytes (see the canonical-padding refinement);
* the version lattice, which has no place for these columns yet.

## Feather V1 mixed physical columns

[`V1/Physical/Defs.lean`](../../../Silmaril/Formats/Feather/V1/Physical/Defs.lean)
relates files that mix fixed-width, variable-width and CATEGORY columns to
their physical columns. It adds no decoder. It reuses:

* the CATEGORY profile's metadata walk (`Category.MetadataAt`,
  `Category.readMetadata`), with each column's union kind given by its cells.
  The `NONE` tag may be elided or stored;
* the contiguous spans from offset 8 to the metadata. A CATEGORY column spans
  its indices and then its separate levels buffer (`Category.extent`);
* the existing per-column relations: `Fixed.ColumnWire`, `Binary.ColumnWire`
  and `Category.CategoryColumnWire`.

Each column's cells are tagged `fixed`, `variable` or `category`, and the
columns keep metadata order. A CATEGORY column's labels are not flattened.
Its physical cells are:

* its `CategoryMetadata`, that is the `levels` array and `ordered`;
* its signed index scalars, read with `Fixed.cellAt`;
* its `utf8` levels as byte cells, read with `Binary.cellAt` from the levels
  buffer.

The checker sends each column to the existing checker of its kind, and
`readFile_sound` is proved from their soundness theorems. For a fixed framing
the relation is functional (`Physical.Wire.unique`): the bytes determine the
table, the tagged cells and the physical columns. The proof uses
`Category.MetadataAt.unique` and the fact that each per-column relation fixes
its cells. `Physical.Wire.unique_input` drops the fixed framing: witnesses over
any two framings of the same input agree. Every
`Fixed.Wire`, `Binary.Wire` and `Category.Wire` is a mixed `Wire`, with the
same columns in the same order (`of_fixed`, `of_binary`, `of_category`).
`of_category` sends the CATEGORY profile's PLAIN `int32` and `utf8` columns to
fixed-width and variable-width columns.

The kernel proves two PyArrow 26.0.1 fixtures:

* [`mixed.feather`](../../../tests/formats/feather-v1/mixed.feather) has five
  columns, `int16`, `bool`, `large_utf8`, `double` and `binary`, each with a
  null. Neither single-kind checker reads it.
* [`mixed-category.feather`](../../../tests/formats/feather-v1/mixed-category.feather)
  has an `int64` column, a CATEGORY column with `int8` indices and levels
  `"lo"` and `"hi"`, and a `large_binary` column, each with a null
  ([`Physical/CategoryExamples.lean`](../../../Silmaril/Formats/Feather/V1/Physical/CategoryExamples.lean)).
  The CATEGORY, fixed-width and variable-width checkers each reject it.

The layer also admits columns with temporal metadata. The metadata relation
reads `TimestampMetadata` (`unit`, optional `timezone`, read as `""` when
absent), `DateMetadata` and `TimeMetadata` (`unit`), with `TimeUnit` codes
0–3. A temporal column is a `Fixed.ColumnWire` tagged with that metadata. Its
stored type must be the one the pinned writer uses (`ToFlatbufferType`):
`INT64` for timestamps, and `INT32` for `date32` and `time32`. The time unit
must be `SECOND` or `MILLISECOND`, because the writer emits `TimeMetadata`
only for `time32` (its `time64` visitor returns `NotImplemented`). The cells
are the raw stored integers. No conversion to instants, dates or times of day
is claimed, and the unit and timezone are only recorded.

The PyArrow 26.0.1 fixture
[`temporal.feather`](../../../tests/formats/feather-v1/temporal.feather) has
`timestamp[ns, tz=UTC]`, `timestamp[s]`, `date32`, `time32[ms]` and
`large_utf8` columns, each with a null. The kernel proves its exact columns
([`Physical/TemporalExamples.lean`](../../../Silmaril/Formats/Feather/V1/Physical/TemporalExamples.lean)).
They include the stored timezone `"UTC"` and the empty one, and the CATEGORY
checker rejects this file at its first temporal column. PyArrow refuses
`date64`, `time64` and `duration` in V1.

Not covered here:

* logical temporal values;
* padding bytes (see the canonical-padding refinement below);
* the version lattice. The shared carrier and the lattice are unchanged.

## Feather V1 canonical writer padding

[`V1/Canonical/Defs.lean`](../../../Silmaril/Formats/Feather/V1/Canonical/Defs.lean)
refines `Physical.Wire` with the padding the pinned writer emits. It does not
tighten `Physical.Wire`. The Arrow 0.16.0 reader (`LoadValues`) slices buffers
without reading their padding, so files with other padding bytes remain in
the physical relation.

Source: `feather.cc` and `feather.h` (`kFeatherVersion = 2`) at
`05b0e4d30b8d6d09b071d7393d1c592573eabc6b`. Every column buffer is written by
`WritePadded`, `WritePaddedWithOffset` or `WritePaddedBlank`. Each one writes
the content bytes, then `PaddedLength(length) - length` bytes of
`kPaddingBytes`, which is declared `= {0}`. The alignment
`kFeatherDefaultAlignment` is 8. The content lengths come from `WriteArray`
and `WriteBinaryArray`:

* the validity bitmap: `(length + 7) / 8`;
* fixed-width values: `w * length`, or `(length + 7) / 8` for `BOOL`;
* offsets: `w * (length + 1)`;
* data: the last offset.

CATEGORY levels are written the same way, after the indices.
`Canonical.Wire` requires every padding span to be zero (`fileBuffers`,
`ZeroPadded`). It does not constrain spare bits inside a bitmap's last
content byte, content bytes, the values in null slots, or the metadata
buffer's padding. The metadata is also written with `WritePadded`, but the
relation does not locate the end of the FlatBuffer.

Results:

* `physical_of_wire` shows that the refinement entails `Physical.Wire`.
* The checker `Canonical.readFile` is proved sound.
* The kernel accepts all thirteen pinned V1 fixtures ([`Canonical/Examples.lean`](../../../Silmaril/Formats/Feather/V1/Canonical/Examples.lean)).
* Two one-byte mutations of `mixed.feather` set a padding byte. One is after
  the validity bitmap of `n`, the other after the data of `b`. Both keep the
  same physical columns (`bitmapPad_physical`), and the canonical check
  rejects them at that span.

The distinction also holds for the relation. Every canonical witness passes
`paddingChecked` (`paddingChecked_of_wire`), because the CATEGORY metadata
reader is complete. So both mutations have no canonical witness for their
framing, and by `excluded_input` for any framing of their bytes
(`bitmapPad_excluded`, `dataPad_excluded`). The older `V1.Int32` profile already requires zero value padding for its
null-free `int32` columns.

## Coverage

Status key:

* **Proof** means a kernel-checked theorem.
* **Test** means a `#guard` or a native or Python check.
* **Unsupported** means the profile does not admit it. A failing checker is a
  checker result. It is not exclusion from the relation unless a theorem says
  so.

Three checkers have completeness theorems. V1 `readTableMetadata` and V1
`readPlainInt32` have iff theorems. The uncompressed V2 point has
`V2.readRows_complete`
([`V2/Complete/Thms.lean`](../../../Silmaril/Formats/Feather/V2/Complete/Thms.lean)):
`Rel limits input table` together with the aggregate row and cell budget
`Body.checkBudget limits table.fields.length table.rowCount = .ok ()` implies
`FileReader.readRows limits input = .ok ⟨table.fields, table.batches⟩`. The
budget is the only extra hypothesis, because `readRows` checks it and `Rel`
does not.

The uncompressed relation is also functional: `V2.Rel.unique` shows that
`Rel limits input table` and `Rel limits input table'` give `table = table'`,
and `V2.flattenRel_unique` does the same for the flattened view. `limits` and
`input` are fixed, and both `WholeWire` witnesses are arbitrary. No budget
hypothesis is needed. Every witness makes the reader stages before the
aggregate check succeed (`readIndex`, the block reads and `decodeBatch`), and
those are functions of the input. The witnesses are not claimed equal: a
record's `body` may be any well-formed rope with the same bytes.

The BUFFER/LZ4_FRAME point is functional too (`V2.Lz4.Rel.unique`,
`V2.Lz4.flattenRel_unique`). `limits` and `input` are fixed, and both witnesses
are arbitrary. The proof has three steps:

* The footer span and footer are fixed by their reads.
* Each record's metadata is fixed by its envelope and `readLz4Metadata`.
* The expanded buffers are fixed up to their bytes by
  `Lz4Frame.BodyWire.unique`. The empty, `-1` passthrough and announced-size
  cases are disjoint, and a compressed buffer's output is fixed by
  `Lz4Frame.decode_eq_ok_iff` under the frame bounds from the announced size.
  The columns then follow from `Body.readColumn_iff`.

It needs no reader completeness.

The BUFFER/LZ4_FRAME reader is also complete (`V2.Lz4.readFile_complete`).
Every `WholeWire` is read successfully, with the same table. One hypothesis
concerns representation, not bytes: each indexed record-body slice of the
input must pass the reader's rope guard
`BodyCompression.Internal.compactSource 32`, which bounds leaf size and depth.
The relation does not mention that guard. The proof uses:

* the index from the outer witnesses;
* the body relation moved onto the reader's slice;
* `Lz4Frame.readBody_complete`, which returns the same plans and byte
  contents;
* the columns moved onto the reader's buffers;
* `Internal.readColumnsUsing_complete`.

The BUFFER/ZSTD point is functional as well (`V2.Zstd.Rel.unique`,
`V2.Zstd.flattenRel_unique`). `limits` and `input` are fixed, and both
witnesses are arbitrary. The proof has three steps:

* The footer span, footer and Schema size are fixed by their reads.
* Each record's metadata size is fixed by its envelope.
* `BodyCompression.BatchWire` over the same schema, record and body bytes
  fixes the fields, metadata and columns. The expanded buffers are fixed by
  contents (`BodyCompression.BufferWire.unique`, `BuffersWire.unique`): the
  empty, `-1` passthrough and announced-size cases are disjoint, and a Zstd
  payload is one dictionary-free Huffman frame under `zstdLimits`.

The Zstd point has no whole-file completeness theorem yet; its frame reader
does (see below). `CheckedFrame.Huffman.decode_complete_of` first reduced
frame-reader completeness to `Task.CompressedBlockComplete`: the
compressed-block reader accepts every block of the relation that fits its
input capacity. Both it and the unconditional `decode_complete` need two
reader bounds that `FrameWire` does not mention:

* the frame input limit;
* the window limit.

Arrow's `zstdLimits` sets both from the buffer, together with the per-buffer
window check in `BufferWire`. Everything else in the frame is proved
unconditionally:

* the magic and header;
* the block chain, whose fuel `input.length / 3` suffices because every block
  consumes its 3-byte header;
* raw and RLE blocks (`plainBlock_complete`);
* the output, content size and checksum trailer.

Below the frame, the literal-section reader is complete
(`Huffman.LiteralState.read_complete`). Raw, RLE, new-tree and treeless
sections of the relation are read with the same result, under the reader's
caps on the consumed bytes and on the regenerated size. The proof rests on:

* `ReverseBits.start_complete` and `read_complete`;
* `SingleStream.readStream_complete`. The first matching entry of a canonical
  table is the wire's entry, by prefix-freeness;
* `FourStream.split_complete` and `decodeTable_complete`;
* the header and envelope readers.

Sequence-table resolution is complete too
(`SequenceTables.Repeat.resolve_complete`). Every section of the relation
whose bytes fit the block's input capacity and whose count fits the command
cap is resolved, with exactly the successor table state. That covers
predefined, RLE, transmitted (FSE-compressed) and repeat descriptions. The
proof rests on:

* `LiteralBlock.readSequenceCount_complete`;
* `FseTable.build_complete` and `selectPredefined_complete`;
* `FseTable.NCount.read_complete` and `readTable_complete`, under the
  normalized-count byte, accuracy-log and symbol caps (`Prefix.Valid`).

The payload stage is complete with no cap beyond the relation
(`SequenceDecode.readResolved_complete`, so `CompressedBlock.payloadComplete`
proves `Task.PayloadComplete`). The relation fixes the end marker, the initial
states, every row, extra-bit and transition field, and the terminal
consumption, and the section fixes the count. The proof reuses
`ReverseBits.start_complete` and `read_complete`.

Bounded execution is complete too (`Sequence.execute_complete`, so
`CompressedBlock.executeComplete` proves `Task.ExecuteComplete`).
`Sequence.execute` accepts every `Runs` whose prior history fits the window,
whose repeat offsets are valid and whose output fits the execution capacity,
with exactly its bytes and offsets. The proof covers overlapping match
copies: the copied bytes are the relation's match bytes, by `copy_sound` and
`match_unique`. The three premises suffice: the relation excludes every
step-level rejection, and the output premise covers the per-step and final
budget checks. So `CompressedBlock.compressedBlockCompleteBounded` holds
outright.

Those three execution bounds are reader-specific: the block relation does not
carry them, so they are explicit premises of
`Task.CompressedBlockCompleteBounded`. At the frame level all three hold:

* `BlockWire` bounds each compressed block's output by the remaining frame
  budget and the block maximum, which is the block's execution capacity;
* along the block chain, every prior state has history within the frame
  window and valid repeat offsets. That invariant starts at the
  dictionary-free initial state and is preserved by raw, RLE and compressed
  blocks: `History.advance` keeps the window suffix, and `Runs` keeps the
  offsets valid.

So `CheckedFrame.Huffman.decode_complete` holds with no compressed-block
hypothesis. Every frame of the relation is read to its output, under the frame
input limit and the window limit, which `FrameWire` does not mention. The
unbounded `Task.CompressedBlockComplete` quantifies over every prior state and
output size. It is no longer used, is stronger than the reader needs, and
stays open.

At the Arrow BUFFER level, descriptor planning and per-buffer ZSTD expansion
are complete (`BodyCompression.Internal.planBuffers_complete`,
`expandBuffer_complete`, `expandBuffers_complete`). The empty, `-1`
passthrough and announced-size branches are each read with the same plan and
logical bytes. The expanded trees are well formed but may differ from the
witness's.

The witness discharges these guards:

* the frame reader's input guard, since the frame input is the payload;
* its window guard, since `BufferWire` bounds the window;
* the frame's per-block budgets;
* the declared-length check;
* the aggregate expansion budget, from `BuffersWire.expandedBound`
  (`checkExpansion_of_buffersWire`).

The remaining preflight budgets are reader caps the relation does not
mention. They must stay explicit for the body and batch lift:

* the per-buffer charge (compressed wire payload plus expanded length) within
  `bufferBytes`, and the total compressed wire payload within
  `compressedBytes`. These are characterized declaratively by
  `measureBufferBytes_complete`;
* the frame-work budgets of `measureFrameWork`: block count, history work and
  entropy work. They are not yet characterized;
* the caller-level checks of `readBuffers`: the body-size and
  descriptor-count caps, the declared body length and alignment, and the
  `compactSource 32` rope guard.

The descriptor-list reader is complete over `BuffersWire`
(`BodyCompression.readBuffers_complete`), with the exact logical buffer
outputs. `BuffersWire` supplies the body well-formedness, the descriptor
layout, every buffer's length word and bytes, and the aggregate expansion
budget. The other admission premises are explicit, as listed above. The
buffer-byte and compressed-byte budgets are stated declaratively. The
frame-work preflight is the only computational premise: the result of
`Internal.measureFrameWork` on the witness's plans. Its scanner charges block
count, history work and entropy work from the raw block headers, before any
block is decoded, and a declarative characterization of that charge is still
missing. The relation itself does not depend on reader success.

For one frame, the frame-work charge is now declarative
(`BodyCompression.FrameWork`). `chargeChain` computes it from the list of
block headers of a framed chain (`HeaderChain`). It keeps the scanner's
retained-history heuristic exactly. These charges bound preflight work by a
formula of the block headers. They do not measure the decoder's actual
history, table or command work. Every frame of the ZSTD frame relation has
such a chain after its header (`frameWire_headerChain`), with raw, RLE and
compressed blocks up to the last block. On the chain, the scanner succeeds
exactly when `chargeChain` fits, and then returns it (`scan_iff`).

Over a buffer's plans this is lifted to `measureFrameWork`. For a ZSTD
buffer of the relation, the bounded `framePrefix` is the magic number and
exactly the frame-header bytes. A successful `parseHeader` reads exactly its
header bytes, and `openFrame` on that prefix recovers the frame's own header
with an empty suffix. So the scan starts at the first block, over exactly the
block bytes. Empty and passthrough plans add nothing.

`PlansCharge` accumulates the frame charges in plan order, declaratively.
Every `BuffersWire` has one (`plansCharge_exists`), and `measureFrameWork`
succeeds exactly when it fits, returning it (`measureFrameWork_iff`,
`frameWork_iff`). `readBuffers_complete_of_charge` and
`readBatch_complete_of_charge` replace the computational frame-work premise
by that fit, and their name budget is declarative too. The Feather file and
collection theorems are lifted too:

* `Zstd.RecordFits` and `Zstd.recordAdmitted_iff`, with
  `Zstd.readFile_complete_of_charge`;
* `zstdCharged`, `zstdAdmitted_iff_charged`, `zstdChecked_complete_of_charge`
  and `readFileWith_standard_complete_of_charge`.

The Zstd point's admission premises are now all declarative: rope guards
and arithmetic limits. `Zstd/Complete/Defs.lean` inventories them, together
with the parse relations that the wire witnesses state as reader equations.

The pinned fixture's readback is derived from `readFile_complete_of_charge`
(`Zstd.Examples.feather_readback`), without running `readFile` or the
frame-work scanner. It uses three determinacy results:

* `HeaderChain.unique` and `PlansCharge.unique`, both relational, so one
  explicit charge derivation settles the frame-work fit for every witness;
* `BuffersWire.plans_of_planBuffers`, which pins the witness's plans, so the
  byte budgets are arithmetic on them;
* the footer equations of the witness, compared with a kernel-evaluated
  `readIndex`.

Component parses and guard computations still evaluated by the kernel:

* `readIndex`, `readEnvelope` and `readMetadata`;
* `planBuffers`, each frame's payload bytes and `parseHeader`;
* `compactSource` on three slices.

The relation witness itself (`feather_rel`) is assembled from
kernel-evaluated component reader steps. `feather_read` still runs the full
checker, as a separate check.

The record reader is complete over `BatchWire` too
(`BodyCompression.readBatch_complete`). It returns the witness's fields,
metadata and typed columns exactly, and buffers with the same plans and
logical bytes. The columns are carried across equal byte contents, because the
reader decodes them from its own expanded trees.

The witness also discharges the schema and record metadata size caps, since
the metadata reads check them. The record-level admission premises beyond the
descriptor list are:

* the `compactSource 32` guard on the schema and record bytes;
* the schema-name budget, a computational premise: the charge that
  `schemaNameBytes` computes;
* the buffer-byte and compressed-byte budgets and the frame-work premise,
  as above.

The Feather V2 Zstd file reader is complete for its relation
(`Zstd.readFile_complete`). Every `Zstd.WholeWire` witness is read with
exactly its table. The witness discharges:

* the index, footer and record framing;
* every record-level check that `BatchWire` covers.

The remaining premises are the reader guards the relation does not
mention, collected in `Zstd/Complete/Defs.lean`:

* file level (`SchemaAdmitted`): the rope guard on the Schema message at
  offset 16, and its schema-name charge. For any record,
  `BodyCompression.schemaNameBytes_of_readSchema` shows that the charge on a
  parsed schema is the sum of the UTF-8 byte sizes of the field names. An
  unnamed field is `""` and is charged nothing, and a shared name span is
  charged once per field. So `SchemaFits` states the guard declaratively
  (`schemaAdmitted_iff`). `readFile_complete_of_fits`,
  `BodyCompression.readBatch_complete_of_names` and
  `Mixed.readFileWith_standard_complete_of_fits` (through `zstdFitted`) use
  it;
* per record witness (`RecordAdmitted`):
  * the rope guards on the record metadata and body;
  * the declarative buffer-byte and compressed-byte budgets;
  * the frame-work preflight result, which is computational.

The relation does not mention reader success.

The mixed collection reader is complete too (`Mixed.readFileWith_complete`).
For a caller-supplied collection, `readFileWith` reads every `WholeWireWith`
witness with exactly its table and slots, given three things:

* each entry is complete on a codec-local admission predicate
  (`CheckedRecordCodec.CompleteOn`), for well-formed input and blocks inside
  it. The file layout supplies both;
* each entry is `Named`. The reader dispatches on the slot the record's own
  `compression` field names, and naming makes that the witness's slot;
* every record of the file is admitted by the entry its slot selects.

Decoder selection needs no extra contract: the reader and the relation both
take the first entry for an id. Soundness is not used.

The built-in entries are complete and named:

* LZ4_FRAME is complete on its body rope guard (`lz4Admitted`);
* ZSTD is complete on the guards of `Zstd.Complete.Defs` (`zstdAdmitted`).

So `readFileWith_standard_complete` covers the default collection.
Uncompressed records need no admission.

The mixed per-record-codec point is functional too (`Mixed.WholeWire.unique`,
`Mixed.RelWith.unique`, `Mixed.Rel.unique`, `Mixed.flatten_unique`). The
table and the per-record codecs are determined, under any codec policy. One
record admits one codec, because the three metadata readers read the same
RecordBatch `compression` slot (field 3):

* the uncompressed `readMessage` requires it absent;
* `readLz4Metadata` and `readMetadata` require it present with `codec` 0 and
  1 (`BodyCompression.plain_not_lz4`, `plain_not_zstd`, `lz4_not_zstd`).

Within a codec, the record's rows are fixed by the uncompressed, LZ4 and
Zstd record lemmas. The mixed point has no completeness theorem.

The Zstd point's buffers use the dictionary-free Huffman frame relation
`CheckedFrame.Huffman.FrameWire`, and that relation is now determinate:
`FrameWire.unique` says the limits and the input fix a frame's output and
header. `FrameWire.unique_of` reduces this to
`Task.CompressedBlockDeterminate` (a single compressed block's result is
determined by its limits, prior state and body), which
`Task.compressedBlockDeterminate` proves. Proved directly in the frame:

* the magic and the header parse;
* the block chain, with its rolling state and residual output budget;
* raw and RLE blocks (`plainBlock_unique`);
* the output concatenation and the trailer.

The obligation needs determinacy of the literal section (`LiteralState.Wire`)
and of the sequence section and its execution
(`CompressedBlock.Huffman.Internal.SequenceWire`).

The literal section is now proved determinate (`LiteralState.Wire.unique`).
The proof covers:

* raw and RLE prefixes (`plain_unique`);
* compressed and treeless envelopes (`envelope_unique`);
* the tree description, since `readTable` is a function;
* the one- and four-stream layout (`streams_unique`);
* Huffman stream decoding (`SingleStream.StreamWire.unique_of_table`). Every
  table that `readTable` returns satisfies `TableWire`, whose left-aligned
  code intervals are disjoint, so the code is prefix-free;
* the reverse-bit start (`ReverseBits.StartWire.unique`).

The sequence section is determinate. Its prefix is
determined by the prior state and its bytes
(`SequenceTables.Repeat.SectionWire.unique`): the count
(`SequenceCountWire.unique`), the mode byte, and each alphabet's table. The
table may be predefined, RLE, transmitted or repeated, and is fixed by
`SequenceTables.TableWire.unique`, `FseTable.NCount.Prefix.Valid.unique` and
`FseTable.TableWire.unique`. The next table state is determined too
(`StateUpdate.unique`). The FSE payload decodes in one way for a fixed section
(`SequenceDecode.PayloadWire.unique`). Its parts are the stream start, the
initial states, the rows, the extra bits and the state transitions, and the
section's count fixes the shape. Execution is determinate too
(`Sequence.Runs.unique`): repeat offsets, literal extents and history
matches. Together these give `CompressedBlock.Internal.SequenceWire.unique`
and `CompressedBlock.Huffman.BlockWire.unique`. Only the existing
dictionary-free relations are covered. Dictionaries, skippable frames and
multi-frame payloads are not admitted.

On the LZ4 path, two codec levels are complete:

* the raw block decoder: `Lz4Raw.decode_eq_ok_iff` characterizes
  `Lz4Raw.decode` by the wire grammar, the denotation and the sizes;
* the frame decoder: `Lz4Frame.decode_eq_ok_iff` states
  `decode bounds input = .ok out ↔ Wire bounds input out`, for the admitted
  single-data-block, dictionary-free frames.

The composition through BUFFER descriptors (`BodyCompression.Lz4Frame.readBody`)
to `Lz4.readFile` is not proved yet.

| Clause | Source | Status | Evidence |
|---|---|---|---|
| V1 `FEA1` framing: magic, metadata length trailer, bounds | [feather.cc][v1cc] | Proof | `V1.LegacyFraming`; fixture framing by `decide` |
| V1 `CTable`/`Column`/`PrimitiveArray` from the metadata bytes; vector order | [feather.fbs][v1fbs] | Proof | `Metadata.MetadataAt`, `readTableMetadata_ok_iff`, fixture `fixture_metadata` |
| V1 signed scalars are non-negative | [feather.fbs][v1fbs] | Proof | `NonnegativeField`; negative `num_rows` mutation has no `MetadataAt` |
| V1 CATEGORY columns: union tag 1, `CategoryMetadata` (levels, `ordered`), signed `INT8`/`INT16`/`INT32`/`INT64` indices, nullable, `utf8` levels after the indices | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (relation, metadata soundness and completeness, metadata uniqueness for a fixed framing, checker soundness, fixture with physical kinds), checker rejection of a malformed tag-2 value and of tag 5 | `V1.Category.Wire`, `readMetadata_sound`, `readMetadata_ok_iff`, `MetadataAt.unique`, `readFile_sound`, `Category.Examples.fixture_wire`, `timestampTag_rejected`, `unknownTag_rejected` |
| V1 timestamp, date and time union metadata (`unit`, `timezone`) with raw stored `INT64`/`INT32` cells, writer's stored types, `time32` units only | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (metadata and checker soundness, fixture with UTC and naive timestamps, date and time); no logical conversion | `Category.TemporalTable`, `Physical.ColumnWire.temporal`, `Physical.TemporalExamples.fixture_wire` |
| V1 CATEGORY with unsigned indices, non-`utf8` levels, null levels or other placements; explicit `NONE` in the PLAIN and INT32 subprofiles; temporal columns in the CATEGORY profile | [feather.fbs][v1fbs] | Unsupported | the `Category` profile restrictions |
| V1 null-free PLAIN `int32` buffers, canonical writer layout | [feather.cc][v1cc] | Proof | `Int32.Wire`, `readPlainInt32_eq_ok_iff`, `fixture_wire_explicit` |
| V1 fixed-width PLAIN `INT8`–`INT64`, `UINT8`–`UINT64`, `FLOAT`, `DOUBLE`, bit-packed `BOOL`, nullable, to physical scalars (float bits kept) | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (relation, checker soundness, fixture with extremes) | `V1.Fixed.Wire`, `Fixed.readFile_sound`, `Fixed.Examples.fixture_wire`; no table carrier yet |
| V1 nullable PLAIN `int32` and `utf8` (validity bitmap, offsets, UTF-8 data), canonical writer layout | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (relation, checker soundness, fixture) | `V1.Plain.Wire`, `readPlain_sound`, `V1.Plain.Examples.fixture_wire` |
| V1 PLAIN `UTF8`, `BINARY`, `LARGE_UTF8`, `LARGE_BINARY` at offset width 4 or 8 (validity bitmap, signed offsets read at full width, raw data bytes; UTF-8 validation only for the `UTF8` types), canonical writer layout, variable-width-only files (mixed files: `V1.Physical`) | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (relation, checker soundness, fixtures with invalid UTF-8, empty vs null and embedded NUL; negative and wide-offset mutations rejected and excluded; adapter to PLAIN `utf8`) | `V1.Binary.Wire`, `Binary.readFile_sound`, `Binary.Examples.fixture_wire`, `LargeExamples.largeUtf8_wire`, `largeBinary_wire`, `negative_excluded`, `wideLast_excluded`, `Binary.utf8_adapter`; no table carrier yet |
| V1 files mixing fixed-width, variable-width and CATEGORY columns, to tagged physical columns in metadata order (CATEGORY as indices, levels and metadata) | [feather.fbs][v1fbs], [feather.cc][v1cc] | Proof (relation reusing the per-column relations and the CATEGORY metadata walk, checker soundness, functionality for a fixed framing, embeddings of the fixed-width, variable-width and CATEGORY relations, two fixtures) | `V1.Physical.Wire`, `Physical.readFile_sound`, `Physical.Wire.unique`, `of_fixed`, `of_binary`, `of_category`, `Physical.Examples.fixture_wire`, `Physical.CategoryExamples.fixture_wire`; no table carrier yet |
| V1 canonical writer padding: zero bytes after each column buffer's content up to its 8-byte padded length (bitmap, values, offsets, data, CATEGORY levels), as a refinement of `Physical.Wire` | [feather.cc][v1cc] | Proof (refinement entails `Physical.Wire`, checker soundness, all physical fixtures accepted, padding mutations keep `Physical.Wire` and have no canonical witness) | `V1.Canonical.Wire`, `physical_of_wire`, `Canonical.readFile_sound`, `paddingChecked_of_wire`, `Canonical.Examples`, `bitmapPad_physical`, `bitmapPad_excluded`, `dataPad_excluded` |
| V1 dictionary encoding, other types, padding/gap variants | [feather.cc][v1cc] | Unsupported | typed `ProfileError` in both V1 profiles |
| V2 footer, Schema, contiguous blocks, EOS | [Columnar.rst][ipcfile], [File.fbs][filefbs] | Proof | `V2.WholeWire` outer fields, `FileReader.readIndex_exact` |
| V2 uncompressed flat `Int32`/`Utf8` with nulls | [Columnar.rst][ipcfile] | Proof (soundness, completeness under the aggregate budget, functionality without it, fixture observation and `Rel`), Test (UTF-8 corruption) | `V2.Rel.unique`, `V2.readRows_sound`, `V2.readRows_complete`, `V2.feather_readRows`, `V2.feather_rel` |
| V2 BUFFER/LZ4_FRAME | [Message.fbs][msgfbs] | Proof (soundness, fixture observation), Test (token corruption) | `Lz4.readFile_sound`, `Lz4.Examples.feather_read`, `corruptMagic_rejected` |
| V2 BUFFER/ZSTD | [Message.fbs][msgfbs] | Proof (soundness, fixture checker run and `Rel` with the exact table, metadata, block header, checker rejections) | `Zstd.readFile_sound`, `Zstd.Examples.feather_read`, `feather_rel`, `corruptSequence_rejected`, `corruptMagic_rejected` |
| V2 `-1` passthrough buffer | [Message.fbs][msgfbs] | Proof (admitted by the relations; arrow-rs fixture in `Lz4.Rel`, branch per descriptor), Test (PyArrow reopen and buffer comparison) | `Lz4.Passthrough.Examples.feather_rel`, `every_witness`; `passthrough.py` |
| V2 per-record codec choice | [Message.fbs][msgfbs] | Proof | `Mixed.join_le`, `join_lt`, `denying_uncompressed_excludes` |
| V2 BUFFER codec entries (first collection seam, buffer level only) | [Message.fbs][msgfbs] | Proof (entry soundness; checked expansion under any sound entry realizes the entry relation with the shared length-word and framing checks; the existing LZ4_FRAME and ZSTD buffer relations and expanders equal those of the concrete entries; ids other than 0 and 1 have no entry) | `CodecEntry`, `EntryBufferWire`, `expandWith_sound`, `lz4_bufferWire_iff`, `zstd_bufferWire_iff`, `lz4_expand_iff`, `zstd_expand_iff`, `lookup_unsupported`; `Mixed.RelWith` keeps its allowlist (see the collection row below) |
| V2 RecordBatch body under a codec collection (descriptor lists per entry, dispatch on the `compression` slot, plain branch as exact slices) | [Message.fbs][msgfbs] | Proof (soundness for collections of sound entries; a named codec id with no entry is rejected by the reader and has no witness; under `standardCodecs`, codec 0 equals the existing LZ4 body relation and reader after `readLz4Metadata`; the existing ZSTD descriptor relation and expander equal the `zstdEntry` ones buffer by buffer, below the ZSTD reader's own budgets and frame-work preflight) | `RecordBodyWire`, `readRecordBody_sound`, `readRecordBody_unsupported`, `RecordBodyWire.unsupported`, `lz4_recordBodyWire_iff`, `lz4_readRecordBody_iff`, `zstd_buffersWire_iff`, `zstd_expandBuffers_toEntry`, `zstd_expandBuffers_ofEntry`; typed columns and the Feather V2 whole file are not dispatched here |
| V2 mixed files over a record-codec collection (declarative; LZ4_FRAME composed from `lz4Entry`, ZSTD kept as its own record witness with its own budgets) | [Message.fbs][msgfbs] | Proof (`Mixed.WholeWire`, `Rel` and `RelWith allowed` equal the collection relations over the default collection restricted to the allowed codecs; over named record codecs a record naming an id with no record codec has no witness; fixture: LZ4-only collection admits, ZSTD-only and plain-denied collections exclude) | `WholeWireWith`, `RelCollection`, `wholeWire_iff`, `relWith_iff`, `rel_iff`, `wholeWireWith_unsupported`, `Collection.Examples`; no new types |
| V2 mixed files, checked reading over a record-codec collection (dispatch on each record's own codec slot; each codec's existing reader and preflight unchanged, including the ZSTD `readBatch` budgets and frame-work limits) | [Message.fbs][msgfbs] | Proof (soundness for collections of sound checked codecs; on the default collection the dispatcher and `Mixed.readFile` succeed together with the same table and corresponding codecs; fixture read through the dispatcher) | `readFileWith`, `readFileWith_sound`, `standardChecked_sound`, `readFileWith_standard_iff`, `Checked.Examples.mixed_readFileWith`; no new types |
| V2 widened carrier (`int64` field type and cell; carrier only) | [Schema.fbs][schemafbs] | Proof (exact embedding of `AbstractTable` and its partial inverse; transported relations stay functional; widened codec-parametric reader agrees with `Mixed.readFileWith`, sound and complete by transport; no reader produces `int64`) | `Wide.widen`, `narrow?_widen`, `widen_of_narrow?`, `Rel.unique`, `readFileWith_eq`, `readFileWith_standard_complete`; Int64 columns not read |
| V2 schema features, dictionaries, nested types, big-endian | [Schema.fbs][schemafbs] | Unsupported | not admitted by any point |
| V2 multi-block or linked LZ4 frames, Zstd dictionaries | [Message.fbs][msgfbs] | Unsupported | outside `Lz4Frame.Wire` and `Huffman.FrameWire` |

[v1fbs]: https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.fbs
[v1cc]: https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.cc
[ipcfile]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format
[filefbs]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs
[msgfbs]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs
[schemafbs]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs

[V2 definitions](../../../Silmaril/Formats/Feather/V2/Defs.lean) ·
[V2 laws](../../../Silmaril/Formats/Feather/V2/Thms.lean) ·
[V2 guards](../../../Silmaril/Formats/Feather/V2/Examples.lean) ·
[V2 native fixture check](../../../tools/feather-v2/Regression.lean) ·
[Arrow IPC file reader](../../../Silmaril/Formats/Arrow/FileReader/Defs.lean) ·
[Arrow body wire relation](../../../Silmaril/Formats/Arrow/Body/Defs.lean)
