# Modern Parquet TIMESTAMP DELTA_BINARY_PACKED V1 writer

`Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.emit` emits a
plaintext Parquet file for one flat signed INT64 leaf, one nonempty
row group and one uncompressed DataPage V1. The immutable input gives
the field name, modern TIMESTAMP descriptor and ordered optional Int64
ticks. The descriptor admits milliseconds, microseconds and nanoseconds
with either `isAdjustedToUTC` value. It interprets the physical words as
UTC instants or local readings at the supplied scale. Tick words pass
through unchanged. The footer uses the existing modern annotation
writer, including matching legacy millisecond or microsecond tags.
[Writer definitions][defs] · [Matching reader](parquet-timestamp-delta.md)

The footer advertises DELTA_BINARY_PACKED (5) and RLE (3). The V1 header
counts all row slots, including nulls, and uses RLE tags for definitions
and repetitions. There is no repetition section in this flat profile.
For a nullable leaf, a four-byte little-endian length precedes one
width-one singleton RLE run per row. Required leaves omit definitions
and refuse nulls. The scalar encoder receives only present values in
row order. An all-null optional page emits a zero-count scalar header.
DataPage V2, other codecs, schema-only and zero-row groups, multiple
leaves or groups, statistics, checksums, indexes and dictionary pages
are outside this profile.

The signed difference check applies to consecutive present values,
including across intervening nulls. Its zero-based destination ordinal
counts scalars, so in `[minInt64, null, 0]` the refusal names scalar
ordinal 1, which is row ordinal 2. The writer refuses signed differences
outside the INT64 range. [Scalar profile](parquet-int64-delta-writer.md)

Planning checks the row, hybrid definition, scalar, page, and file
budgets before packing either levels or scalar payload. The default
caps are 32 MiB for the whole file, 16 MiB each for page body and delta
bytes, and 1,048,576 rows or present ticks. Caller-supplied original
reader limits also cover the footer, traversal, page header, V1 levels
and delta block geometry. Measured lengths fit the signed-i32 page
fields and unsigned-i32 footer trailer. The bounded Compact writer
charges the remaining footer allowance before assembly. The delta
profile uses fixed blocks of 128 differences with four 32-slot
miniblocks. Work follows bounded planning, packing and a single checked
page decode.

The file is returned after the public reader opens the exact emitted
snapshot, checks the single page and recovers the source annotation and
optional slots. `emit_fileWire` identifies the measured layout and exact
byte assembly. `emit_readback` proves success of the public group reader
under the same limits and preserves the checked original footer, chunk,
header and payload extents through `PageWire`. The page witness relates
the exact V1 sections and scalar stream to the original bytes.
[Lean laws][thms]

## Reproduce

The native regression checks required and nullable layouts across all
scales and both timestamp conventions. It exercises negative ticks, null
gaps, an all-null page, overflow at a present scalar, and exact versus
one-under file, row, definition, header, page, and scalar limits.

The independent oracle reads seven hash-pinned complete files generated
by Lean. It checks the original page and footer extents and encodings
with Thrift 0.25.0, and reads back the exact signed nullable ticks with
PyArrow and Arrow C++ 26.0.1. The cases cover all scales and both epoch
conventions, include a multi-block scalar page and a 64-bit residual,
and use no substituted payloads. [Oracle and whole-file hashes][oracle]

With the pinned Python environment active, run from the root.

```sh
lake build --wfail parquet-page-regression +Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Axioms
make check CHECK_TARGETS='parquet-page-regression +Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Axioms'
lake env leanchecker --fresh Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Thms
python -I scripts/parquet-timestamp-delta-v1-writer/check.py
```

[defs]: ../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Thms.lean
[oracle]: ../../../scripts/parquet-timestamp-delta-v1-writer/check.py

## Ordered row groups

`Writer.Groups.emit` writes the same modern flat required or optional
INT64 TIMESTAMP leaf and exactly one uncompressed DataPage V1 per input
group. The input is a list of ordered optional tick lists. Each group
starts a fresh signed delta stream. Across a group boundary, even a
jump from near signed minimum to signed maximum needs no delta. Within
a group, an overflowing signed difference reports the zero-based group
and destination present-scalar ordinal, including across nulls.
A nonempty all-null optional group is valid. A zero-row group refuses at
its original group ordinal, and an empty group list refuses as an empty
file plan.

The new inclusive defaults are 4,096 groups and 1,048,576 total rows.
The original page, level, scalar and framing caps apply at each group.
The original 32 MiB file cap and Compact reader limits apply to the
whole file. The shared page planner measures each header, level section
and fresh scalar stream. The group walk adds their sizes in order and
checks the cumulative extent while reserving the trailer. The shared
Compact writer then encodes one footer within the remaining file and
footer caps. Planning retains bounded header and footer bytes and scalar
plans before page-body packing.

`Groups.emit_fileWire` binds the measured layout and adjoining original
spans to the emitted snapshot. `Groups.emit_readback` folds the public
`Delta.readGroup` over the exact footer ordinals and recovers the original
group cuts, nullable ticks, scale and UTC/local annotation. The ordinal
page witness identifies the original frame and exact scalar and level
sections on those bytes.
[Ordered writer](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Groups/Defs.lean) ·
[Readback laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Groups/Thms.lean)

The native regression checks multiple groups, an all-null optional
group, signed extrema in separate groups, a signed-overflow refusal
across a null within one group, and exact and one-under group, row, file
and footer limits. The oracle independently checks six hash-pinned
complete Lean-emitted files covering all three scales and both
annotations. It checks each Thrift page header, level section, bound
column extent and group/footer count, and uses PyArrow 26.0.1 to recover
each group's ticks in order. The Thrift version is 0.25.0.

```sh
roots='parquet-page-regression +Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Thms
python -I scripts/parquet-timestamp-delta-v1-groups/check.py
```

[Independent multi-group oracle](../../../scripts/parquet-timestamp-delta-v1-groups/check.py)
