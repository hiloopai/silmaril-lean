# Selected PLAIN Parquet TIMESTAMP with LZ4_RAW

`Timestamp.Leaf.Lz4Raw.readAll` reads one selected flat nullable modern
INT64 TIMESTAMP leaf from a checked Parquet snapshot. The leaf argument is
the serialized schema-node ordinal, with root at zero. The binder retains
the original field name, unit (milliseconds, microseconds or nanoseconds)
and epoch interpretation. Adjusted timestamps have the UTC annotation in
Arrow Events. Unadjusted timestamps retain local ticks without a timezone.
Every present slot retains the original signed INT64 word at that unit.

`readGroup` and `readBound` require a `Selection` that carries proof of
optionality and a successful modern bind of the same leaf. The shared
scalar group reader requires the same evidence for its LZ4_RAW profile.

This opt-in entry point requires footer codec 7, LZ4_RAW. It uses the
PLAIN footer policy with optional RLE level encoding and absent dictionary
and legacy index-page offsets. Each admitted data page uses PLAIN with an
original V1 or V2 header. The selected chunk must pass the existing Snapshot,
span, page-count, row-count and byte limits. Existing timestamp entry points
retain their codec and encoding policies.

## Original pages and failures

The reader uses the existing scalar group walk and `ScalarPage.prepareFor`.
It checks the whole original frame chain and its declared slot sum before
the page-body walk. If present, the CRC covers the whole original stored
body. V1 expands the exact whole body as one raw LZ4 block, then reads the
definition section and the PLAIN words. V2 reads the original uncompressed
definition prefix and requires zero repetition bytes. Both declared extents
bound the prefix. A true or omitted flag applies LZ4_RAW to the exact value
suffix. A false flag passes that suffix through with the declared literal
extent. The original definition mask determines which slots have physical
words.

`readGroup_wire` retains the original ordered framed chunk, the shared
`PlainWire` witness for each page and the exact signed nullable ticks.
`checkGroupWith_exact` ties the checked frames to the original snapshot.
`PreparedWire` and `parameters_sound` supply the original V1 body or V2
definition and value extents and the effective codec. `exactPayload_lz4Raw`
exposes the exact block relation and `exactPayload_v2Literal` exposes
literal value bytes.

`readBound_reference` and `readAll_first_error` give one Events batch per
complete group in footer order, keeping its row count and the exact earlier
prefix on failure. Once framing and counts are admitted, page failures
retain the page ordinal and absolute header offset. Framing refusals such
as a negative advertised size retain the original typed framing cause and
group ordinal through the shared page walker.

[Public laws](../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Thms.lean) ·
[Parquet 2.14.0 LZ4_RAW](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4_raw) ·
[Page header IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift) ·
[Timestamp semantics](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#timestamp)

## Independent verification

Pinned PyArrow 26.0.1 writes eight genuine files with LZ4_RAW, nullable
UTC or local ticks, signed endpoints, an all-null group and a multipage
group. V2 files include literal suffixes with present values. Thrift 0.25.0,
pinned liblz4 v1.10.0, and the independent level and PLAIN word comparator
check the original signed counts, footer codec, page tags, CRCs, declared
extents and exact group observations. The Lean driver compares the Events
schema, group boundaries and ticks against those observations. It also
checks schema-only input and separate labeled CRC, expanded size, raw
block tail and negative-size refusals at the second page of a late group,
with the complete earlier Events prefix. Separate admission tests cover
required leaves, other codecs, other encodings and legacy codec refusal.
A Compact Thrift edit removes only `LogicalType` from the four-group V1
UTC micros carrier. PyArrow still reads the original codec-7 pages and
ticks, and Lean's legacy binder still opens the carrier. The Lean driver
checks the modern opener's missing-field error and verifies at elaboration
that the legacy bound leaf and its optionality proof cannot call either
bound reader or the shared codec-7 group reader.

[Fixture hashes](../../scripts/parquet-timestamp-lz4-raw-oracle/fixtures.json) ·
[PyArrow/Thrift wheel pins](../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
roots='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms +Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarAndDictionary.WithV1.AllCodecs.Thms'
lake build --wfail $roots
make check CHECK_TARGETS="$roots"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-lz4-raw-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-scalar-dispatch-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-all-dictionary-v1-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-lz4-raw-oracle/check.py
python3.13 -I scripts/parquet-timestamp-scalar-dispatch-oracle/check.py
python3.13 -I scripts/parquet-timestamp-all-dictionary-v1-oracle/check.py
python3.13 -I scripts/parquet-timestamp-snappy-oracle/check.py
```
