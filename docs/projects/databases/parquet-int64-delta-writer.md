# Bounded Parquet signed INT64 delta scalar writer

`Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.encode` writes one exact
DELTA_BINARY_PACKED scalar slice from an immutable ordered `List Int64`.
It supplies the value-encoding prerequisite for the existing modern
TIMESTAMP delta reader. Values are physical signed ticks. The encoder
takes no timestamp annotation and performs no rescaling or timezone
conversion. The separate [TIMESTAMP V1 file writer](parquet-timestamp-delta-v1-writer.md)
adds definition levels, page framing and modern footer annotations.
[Definitions][defs] · [TIMESTAMP reader](parquet-timestamp-delta.md)

The block geometry is fixed at 128 deltas and four 32-value miniblocks.
Each block chooses its signed minimum delta and each active miniblock
chooses the smallest unsigned residual width, including zero and 64.
Payloads use little-endian bit packing. Unused width bytes and the unused
slots of the final active miniblock are zero. An empty input emits the
complete header with a zero first value. A singleton records its first
value with no delta block.

Adjacent differences use mathematical integers. Differences outside
`[-2^63, 2^63-1]` are refused at the zero-based destination ordinal,
including across block boundaries. The underlying decoder supports
two's-complement wrap as specified. This writer admits the narrower
non-wrapping difference profile and can still emit the full unsigned
64-bit residual range. [Reader and format reference](parquet-delta-binary-packed.md)

The encoder shares the reader's caller-supplied byte, value, block,
block-size and miniblock-count caps. The count must also fit the
nonnegative signed-i32 header field. Planning inspects at most one
value beyond the count cap, checks the required block count, and debits
the exact header and block lengths before packing. Work is bounded by
the admitted values and number of fixed-size blocks, including padding,
plus the encoded byte limit. Before returning, the encoder checks the
measured length and performs one exact readback with the same limits.
`encode_roundtrip` returns the unchanged signed words. `encode_exact`
also relates the whole output slice to the decoder AST and checked
limits. [Lean laws][thms]

## Reproduce

The native page regression covers empty and singleton emission, a
zero-width miniblock, full-width residuals, multiple blocks, an incomplete
tail, both signed overflow directions, and exact and one-under bytes,
values, block count and geometry limits.

The interop oracle uses PyArrow and Arrow C++ 26.0.1 and Thrift 0.25.0.
It regenerates six single-column, single-group uncompressed DataPage V1
seed files and substitutes exactly the Lean-produced scalar bytes. The
oracle retains PyArrow's original definition levels and modern annotation,
then updates the page and footer sizes with Thrift. The labeled carriers
exercise milliseconds, microseconds and nanoseconds in both UTC and local
conventions, required and optional leaves, negative ticks, signed
endpoints, an all-null page and a multi-block scalar slice. A separate
spec parser checks the raw words and the pinned scalar hashes. PyArrow
then reads the substituted files and compares the exact nullable signed
ticks. [Oracle and pins][oracle]

With the pinned isolated Python environment active, run from the root.

```sh
lake build --wfail parquet-page-regression +Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Axioms
make check CHECK_TARGETS='parquet-page-regression +Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Axioms'
lake env leanchecker --fresh Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Thms
python -I scripts/parquet-int64-delta-writer/check.py
```

[defs]: ../../../Silmaril/Formats/Parquet/DeltaBinaryPacked/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Parquet/DeltaBinaryPacked/Writer/Thms.lean
[oracle]: ../../../scripts/parquet-int64-delta-writer/check.py
