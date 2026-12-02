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

[defs]: ../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Defs.lean
[thms]: ../../Silmaril/Formats/Parquet/Timestamp/Leaf/Delta/Writer/Thms.lean
[oracle]: ../../scripts/parquet-timestamp-delta-v1-writer/check.py
