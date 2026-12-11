# Required Parquet TIMESTAMP V2 dictionaries with LZ4_RAW

`Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required` reads one flat required
INT64 TIMESTAMP leaf at its original serialized schema-node ordinal, with
the root at zero. The original footer must carry the modern
`LogicalType.TIMESTAMP` annotation on that leaf, including for schema-only
files. The Arrow field retains its name and unit. It is required, with
timezone `UTC` for adjusted ticks and no timezone annotation for local
ticks. Every output is the original signed tick.
[Definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V2/Required/Defs.lean) ·
[Parquet 2.14.0 TIMESTAMP](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#timestamp)

Each selected chunk uses codec 7 and begins with one PLAIN dictionary,
followed by at least one RLE_DICTIONARY Data Page V2. A PLAIN page starts an
optional terminal suffix. The original footer identifies the dictionary and
first data offsets. Its selected column count must equal the group row
count. The original V2 header must have equal row and value counts, zero
nulls, and zero repetition and definition byte lengths. Both required
level widths are zero. The whole original stored data body is therefore
the value section. The resolved `is_compressed` flag selects exact
LZ4_RAW expansion for true or omitted and exact literal bytes for false.
Any page CRC is verified against the original stored body before decoding.
References consume the whole width-prefixed Hybrid stream and resolve one
in-range index per slot. PLAIN fallback consumes exactly one little-endian
word per slot. Data page counts sum to the original group row count.
[Parquet 2.14.0 Thrift schema](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift) ·
[LZ4_RAW framing](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4_raw)

The required V1 and V2 readers share the checked chunk walk and resource
limits. Stored and cumulative expanded chunk limits default to 64 MiB
each. The dictionary cap is 1,048,576 entries and 8 MiB stored and expanded,
also subject to the page caps. The reference budget charges the entire
expanded reference stream, including its width byte, and every reference
slot for either flag. It defaults to 16 MiB and 1,048,576 slots. Per-page
index, level and body bounds also apply. Framing, header admission and
budgets precede dictionary and data payload decoding. Within each ordered
page check, a failing page retains its zero-based ordinal, including the
dictionary at zero, and absolute header offset.
[Required V1 dictionary](parquet-timestamp-required-lz4-dictionary-v1.md) ·
[Nullable V2 dictionary](parquet-timestamp-lz4-dictionary-v2.md) ·
[Required PLAIN](parquet-timestamp-required-lz4-raw.md)

`openLeaf_wire` identifies the original selected annotation and
required layout. `checkGroup_wire` gives the original frame chain,
offsets, phase order, resource bounds and exact counts. `page_wire`
accounts for the whole stored body with both level spans empty, the exact
expanded bytes, an all-present mask and the signed reference or PLAIN
result. Its `V2.BodyWire.suffix_storage` law resolves the original flag
to exact LZ4_RAW framing or literal byte equality. `readGroup_wire`
preserves all signed ticks in page order. The first-error laws retain the
original page and group locations and all earlier complete Events batches.
IPC emits after source EOS. Its readback theorem preserves the required
descriptor and group cuts.
[Profile laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V2/Required/Thms.lean)

## Reproduce the checks

CPython 3.13.5, PyArrow 26.0.1, Thrift 0.25.0 and liblz4 1.10.0 check nine
genuine nonempty files plus schema-only IPC. The selected leaf follows an
INT32 decoy. The files cover all three units, both epoch interpretations,
signed endpoints, multiple reference pages, and genuine compressed and
literal bodies in both the reference and fallback branches. Thrift and
liblz4 independently account for the original annotations, framing, CRCs,
counts, both empty level spans and signed ticks. The oracle checks
the emitted IPC with PyArrow, including V5 metadata, EOS and batch cuts.

A labeled mutation omits a true flag and keeps the original stored body.
Other labeled mutations exercise required-level and count failures,
flag and extent failures, out-of-range and excess indices, CRC faults,
a return to references, exact PLAIN width, and the original locations of
competing late errors. Bound controls exercise cumulative and per-page
limits. A genuine small fallback and its nonzero-null header edit are
bundled for the native regression. The manifest pins the synthetic
Parquet bytes under the repository's MIT license.
[Oracle and mutations](../../../scripts/parquet-timestamp-required-lz4-dictionary-v2-oracle/check.py) ·
[Fixture SHA-256 hashes](../../../scripts/parquet-timestamp-required-lz4-dictionary-v2-oracle/fixtures.json) ·
[Runtime regression](../../../tools/parquet-timestamp-required-lz4-dictionary-v2/ParquetTimestampRequiredLz4DictionaryV2Regression.lean) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Thms parquet-timestamp-required-lz4-dictionary-v2-regression'
predecessors='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms parquet-timestamp-required-lz4-dictionary-v1-regression parquet-timestamp-lz4-dictionary-v2-regression'
make check CHECK_TARGETS="$targets $predecessors"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-required-lz4-dictionary-v2-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-required-lz4-dictionary-v2-oracle/check.py
```
