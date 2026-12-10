# Required Parquet TIMESTAMP V1 dictionaries with LZ4_RAW

`Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required` reads one flat, required
INT64 TIMESTAMP leaf at its original serialized schema-node ordinal. The root
is ordinal zero. The selected footer leaf must carry the modern
`LogicalType.TIMESTAMP` annotation, including on schema-only files. The output
retains the original name and millisecond, microsecond or nanosecond unit.
Adjusted ticks have Arrow timezone `UTC`. Local ticks have no timezone
annotation. All values are present, signed INT64 ticks.
[Definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V1/Required/Defs.lean) ·
[Parquet 2.14.0 TIMESTAMP](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#timestamp)

The original selected chunk must use codec 7, with PLAIN and RLE_DICTIONARY
declared in its footer and RLE permitted for level metadata. One leading
PLAIN dictionary is followed by at least one RLE_DICTIONARY Data Page V1.
A PLAIN data page starts an optional terminal suffix. The two footer offsets
identify the original dictionary and first data header. The reader requires
zero maximum repetition and definition levels and both V1 level encoding
tags to be RLE. Consequently the whole expanded body is the value section.
The width-prefixed Hybrid index stream must consume exactly that section,
supply one in-range reference per slot and resolve within the chunk-local
dictionary. A fallback page must supply exactly one little-endian PLAIN
word per slot. Page counts sum to the original group row count, which
must equal the selected column's declared count.
[Parquet 2.14.0 encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md) ·
[LZ4_RAW framing](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4_raw)

Checks apply the page and row bounds and the per-chunk limits for stored
and cumulative expanded bodies, defaulting to 64 MiB each. The dictionary
has an entry limit of 1,048,576 and an 8 MiB stored and expanded limit,
also subject to page limits. The cumulative reference budget counts the
whole expanded reference body, including its width octet, and all reference
slots. It defaults to 16 MiB and 1,048,576 slots. Per-page Hybrid limits
also apply. The decoder verifies any CRC against the original stored body
before expansion. Admission checks framing, header order, and budgets
before dictionary and data payload decoding. Within the data decode, the
first failed page retains its zero-based ordinal, counting the dictionary
as zero, and absolute header offset. Framing and reached header errors
also carry this location. The Events source retains completed groups
and the original group ordinal if a later group fails. IPC applies
the existing input and output limits and writes after source EOS.
[Required PLAIN profile](parquet-timestamp-required-lz4-raw.md) ·
[Nullable V1](parquet-timestamp-lz4-dictionary.md) ·
[Nullable V2](parquet-timestamp-lz4-dictionary-v2.md)

`openLeaf_wire` links the exact snapshot, leaf ordinal, modern footer
annotation and required level layout. `checkGroup_wire` identifies the
original checked frame chain, offsets, order, budgets and row totals.
`page_wire` accounts for the entire expanded body and the exact index or
PLAIN results with an all-present mask. Compose it with the
dictionary reader's `readEntriesWithCodec_wire` for the original stored
dictionary, exact expansion and signed entries. `readGroup_wire`
preserves physical tick order and excludes missing output. The Events
reference and first-error laws preserve completed groups and indexed
failures, and `convert_readback` proves exact checked IPC readback of the
required descriptor and group batches.
[Profile laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V1/Required/Thms.lean) ·
[Dictionary expansion laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Dictionary/Snappy/Thms.lean)

## Reproduce the checks

The oracle uses CPython 3.13.5, PyArrow 26.0.1, Thrift 0.25.0 and liblz4
1.10.0. It generates eight original nonempty required V1 carriers and a
schema-only file. They cover all three units, both epoch interpretations,
both signed INT64 endpoints, multiple reference pages, and genuine
dictionary-to-PLAIN fallback. The selected column follows an INT32 decoy.
Thrift, liblz4 and an independent Hybrid and PLAIN comparator account for
the original annotations, offsets, CRCs, counts and signed ticks. PyArrow
reads both the original Parquet and the emitted IPC. IPC checks include
the required descriptor, batch boundaries, exact ticks, V5 and EOS.

Labeled edits cover both invalid V1 level tags, reference and fallback
bodies that contain actual optional definition bytes, exact counts,
out-of-range indices, CRC and raw-block errors, a return to references
and a malformed late header. Limits are tested with exact acceptance and
one-under refusal. The earlier Events group and the precedence of the
source error over IPC output admission are checked on a late failure.
The fixture manifest pins the synthetic input bytes under the repository's
MIT license. The offline native regression uses the bundled genuine
fallback carrier and its out-of-range-index mutation.
[Oracle](../../../scripts/parquet-timestamp-required-lz4-dictionary-v1-oracle/check.py) ·
[Fixture SHA-256 hashes](../../../scripts/parquet-timestamp-required-lz4-dictionary-v1-oracle/fixtures.json) ·
[Runtime regression](../../../tools/parquet-timestamp-required-lz4-dictionary-v1/ParquetTimestampRequiredLz4DictionaryV1Regression.lean) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms parquet-timestamp-required-lz4-dictionary-v1-regression'
predecessors='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms parquet-timestamp-lz4-dictionary-regression parquet-timestamp-lz4-dictionary-v2-regression parquet-timestamp-required-lz4-regression'
make check CHECK_TARGETS="$targets $predecessors"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-required-lz4-dictionary-v1-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-required-lz4-dictionary-v1-oracle/check.py
```
