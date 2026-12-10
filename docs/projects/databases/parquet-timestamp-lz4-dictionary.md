# Nullable Parquet TIMESTAMP V1 dictionaries with LZ4_RAW

`Timestamp.Leaf.Lz4Raw.Dictionary.V1` selects one flat nullable modern INT64
TIMESTAMP leaf at its original serialized schema ordinal. The existing codec-7
nullable binder retains the checked snapshot and requires the modern annotation
on that exact leaf, including for schema-only input. Output keeps the field
name, validity and signed ticks in the declared millisecond, microsecond or
nanosecond unit. Arrow uses `UTC` for adjusted ticks and no timezone annotation
for local ticks.
[Definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V1/Defs.lean) ·
[V2 dictionary profile](parquet-timestamp-lz4-dictionary-v2.md)

Each original group must use codec 7. The footer declares PLAIN and
RLE_DICTIONARY, may declare RLE levels, and supplies the exact dictionary and
first data offsets. A chunk starts with one PLAIN dictionary, then one or more
RLE_DICTIONARY Data Pages V1. A first PLAIN data page starts an irreversible
fallback suffix in that same chunk. The shared sequence check rejects a later
return to references. A repeated dictionary, a legacy encoding tag, or a V2
data page produces an indexed typed refusal. Codec-7 PLAIN-only admission and
the existing Snappy, GZIP and Zstandard profiles have separate entry points.
[Parquet format 2.14.0 encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md) ·
[LZ4_RAW framing](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4_raw)

The checked frame walk admits the compressed chunk span and sums the decoded
body sizes advertised by the original headers, including the dictionary,
before expanding anything. The default stored and cumulative expanded body
bounds are 64 MiB each. The dictionary has a 1,048,576-entry limit and an
8 MiB stored and decoded body limit, also capped by the per-page ceilings.
Individual levels and index streams use the existing Hybrid byte and count
bounds. Each page's stored extent and any CRC are checked before expansion.
V1 expands the whole body, then uses the checked definition mask. Its
width-prefixed Hybrid indices must consume the exact reference suffix and
resolve within the chunk-local dictionary. Fallback decodes one signed PLAIN
word per present slot.
[Dictionary and checksum laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Dictionary/Snappy/Thms.lean) ·
[Hybrid index laws](../../../Silmaril/Formats/Parquet/DictionaryIndex/Thms.lean)

`openLeaf_wire` links the exact snapshot and original modern footer field.
`checkGroup_wire` binds the original column, frames, offsets, cumulative
bound and encoding order. The bounded dictionary expansion theorem gives
the exact signed PLAIN entries; the data-page laws give the original
validity mask and resolved or PLAIN words. `readGroup_wire` preserves that
validity and signed tick order at the typed boundary. Events retain earlier
complete groups and the first group failure. `convert_readback` preserves
the full group observation and nullable descriptor through checked IPC
readback after source EOS. IPC also applies input file, group and row caps.
The expanded-body budget is per selected chunk.
[Profile laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V1/Thms.lean) ·
[Fallback and index readback laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Fallback/Snappy/Thms.lean)

## Verification

CPython 3.13.5 and PyArrow 26.0.1 generate six dictionary-only carriers
covering both epoch interpretations at all three units, plus a genuine
fallback carrier and a schema-only carrier. The selected field follows an
INT32 decoy. Rows include nulls, repeats and both signed INT64 endpoints.
Thrift 0.25.0, liblz4 1.10.0 and an independent level and word comparator
verify the original offsets, sizes, CRCs, modern annotation, dictionary
entries and page observations. PyArrow independently checks emitted IPC
descriptors, batch boundaries, signed ticks, V5 metadata and EOS.

The native oracle checks typed refusals for out-of-range references, an
invalid bit width, dictionary CRC, legacy dictionary tags, a second
dictionary, a return to references, and a missing PLAIN footer declaration.
Separate controls exercise V2, required leaves, converted-only annotations,
other codecs and cumulative or dictionary limits. It checks the earlier
complete Events group and IPC source-error precedence on late edits.
The fixture manifest pins the synthetic Parquet bytes under the repository's
MIT license. Two inputs are bundled for the offline native regression.
[Oracle and labeled mutations](../../../scripts/parquet-timestamp-lz4-dictionary-oracle/check.py) ·
[Fixture SHA-256 hashes](../../../scripts/parquet-timestamp-lz4-dictionary-oracle/fixtures.json) ·
[Runtime regression](../../../tools/parquet-timestamp-lz4-dictionary/ParquetTimestampLz4DictionaryRegression.lean) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms parquet-timestamp-lz4-dictionary-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-lz4-dictionary-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-lz4-dictionary-oracle/check.py
```
