# Selected PLAIN Parquet TIMESTAMP with LZ4_RAW

`Timestamp.Leaf.Lz4Raw.readAll` reads one selected flat nullable modern
INT64 TIMESTAMP leaf from a checked Parquet snapshot. The leaf argument is
the serialized schema-node ordinal, with root at zero. The binder retains
the original field name, unit (milliseconds, microseconds or nanoseconds)
and epoch interpretation. Adjusted timestamps have the UTC annotation in
Arrow Events. Unadjusted timestamps retain local ticks without a timezone.
Every present slot retains the original signed INT64 word at that unit.

This opt-in entry point requires footer codec 7, LZ4_RAW. It uses the
PLAIN footer policy with optional RLE level encoding and absent dictionary
and legacy index-page offsets. Each admitted data page uses PLAIN with an
original V1 or V2 header. The selected chunk must pass the existing Snapshot,
span, page-count, row-count and byte limits. Existing timestamp entry points
retain their codec and encoding policies.

## Public entry points

| Entry point | Contract |
| --- | --- |
| `Lz4Raw.openLeaf`, `Lz4Raw.readAll` | Open the original bytes with the modern binder and require an optional leaf, including for schema-only input. |
| `Lz4Raw.Selection`, `Lz4Raw.readGroup`, `Lz4Raw.readBound` | The public subtype constructor and both bound readers require `Bound.ModernOptional` for the exact bound leaf. The proof records optionality and a successful modern open. |
| `Leaf.selectLz4RawChunk`, `Leaf.Internal.selectChunkFor` | The dedicated selector and the shared chunk walk's `ChunkPolicy.lz4RawPlain` constructor require the same proof. `selectLz4RawChunk_sound` ties the selected chunk to the original group, column and span. |
| `ScalarDispatch.Profile.selectChunk`, `checkGroupWith`, `readGroupWith` | The nullable codec-7 route goes through `Profile.lz4RawPlain`, whose public constructor requires the same proof. The old projection to an ordinary `ChunkEncoding` is gone. |
| `Leaf.ChunkEncoding`, `Leaf.selectChunkWith`, `Leaf.selectChunk` | The predecessor policies retain their existing codec and metadata checks. The standard chunk policy and the standard scalar profile likewise exclude codec 7. |
| `MixedGroups.decodePlan` | Decode a supplied `MixedGroups.Plan` into typed `Leaf.Slots bound`. The public `Plan.plain` constructor takes a chunk and a list of data pages from the caller. |
| `Events.rowsAtWith`, `Events.groupSourceWith`, `Events.readBoundWith` | Take a caller-supplied group decoder. The decoder's typed slots become rows under the bound leaf's schema, and the source pulls groups in footer order. |
| `Events.ToIpc.convertGroups`, `Events.ToIpc.convertGroupsUsing` | Take the same kind of group decoder and emit IPC after EOS. `convertGroups` opens the leaf under the supplied annotation profile and input limits. `convertGroupsUsing` takes the caller's open result. |

`Leaf.Bound` and `Snapshot.Checked` have private constructors. The public
`Chunk` and `ScalarDispatch.CheckedGroup` constructors build records of
metadata, spans and frames. The checked group readers take a bound leaf and
an ordinal and select the original chunk themselves. The shared policy's
`admitsCodec` and `admitsMetadata` methods inspect only the selected policy
and footer values. Constructing the codec-7 policy still requires evidence
for that bound leaf.

The supplied-frame `ScalarDispatch.decodePlain`, `decodeSelected` and
`decodePage` return physical nullable INT64 slots. They use the leaf's level
layout and the caller's codec and frame, and `decodePage` also uses the
caller-supplied encoding declarations. `PlainWire`, `PageWire` and their
soundness laws describe that physical operation. `ScalarPage.prepareFor`,
`Payload.decode` and the raw LZ4 block decoder likewise operate on supplied
parameters and bytes. The payload laws describe the exact extents and block
semantics of those operations.

In the PLAIN branch, `MixedGroups.decodePlan` takes the codec from the
supplied chunk and walks the supplied frames in order. It calls
`Leaf.Internal.decodeFrame`, which rejects CRC-bearing frames and uses
`Timestamp.Page.decode` to interpret the payload slice in the bound snapshot
as typed ticks under the bound descriptor. The caller is responsible for
associating the plan's chunk and frames with the intended group and leaf.
`MixedGroups.planGroup` and `MixedGroups.readGroup` select the original
chunk themselves and reject codec 7.

The Events and IPC adapters trust the caller's decoder for codec and
encoding admission, frame association, and the slots and row count returned
for each group. A caller can intentionally open a converted-only leaf with
`Leaf.openLeafWith .allowConvertedOnly` for Events or select
`.allowConvertedOnly` in `Events.ToIpc.convertGroups` for IPC. A supplied
decoder can use a PLAIN plan or interpret physical slots with the bound
descriptor. This path emits the caller's converted-only interpretation
entirely outside the checked codec-7 TIMESTAMP profile. Admission to that
nullable profile requires `Bound.ModernOptional` for the exact snapshot and
leaf ordinal through the evidence-bearing entry points above. The companion
required profile has its own evidence and IPC entry point. Nullable modern
V1 dictionaries and PLAIN fallback have a dedicated chunk policy and IPC reader.
[Required LZ4_RAW](parquet-timestamp-required-lz4-raw.md) ·
[V1 LZ4_RAW dictionaries](parquet-timestamp-lz4-dictionary.md)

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

[Public laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Thms.lean) ·
[Checked chunk laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Thms.lean) ·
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
ticks, and Lean's legacy binder still opens the carrier. Lean checks the
modern openers' missing-field error and verifies at elaboration that the
old `selectChunkWith .lz4RawPlain` followed by `ScalarDispatch.decodePage`
is unavailable. It also checks the evidence requirement on the new selector,
both policy constructors, the profiled selector, the profiled group checks
and readers, and both bound readers. On all four groups, the predecessor
PLAIN and scalar selection routes return `chunkCodec 7` before reaching
the decoder. Supplying the original frame extents directly still decodes the
physical slots. On all eight modern files the new selector-plus-decoder
route agrees with the checked group reader, alongside the Events comparison.

[Lean controls](../../../scripts/parquet-timestamp-lz4-raw-oracle/Check.lean) ·
[Fixture hashes](../../../scripts/parquet-timestamp-lz4-raw-oracle/fixtures.json) ·
[PyArrow/Thrift wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
roots='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms'
roots="$roots +Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarAndDictionary.WithV1.AllCodecs.Thms"
roots="$roots +Silmaril.Formats.Parquet.Timestamp.Leaf.Uncompressed.Dispatch.V2.Thms"
lake build --wfail $roots
make check CHECK_TARGETS="$roots"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-lz4-raw-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-scalar-dispatch-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-scalar-codecs-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-all-dictionary-v1-oracle/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-snappy-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-lz4-raw-oracle/check.py
python3.13 -I scripts/parquet-timestamp-scalar-dispatch-oracle/check.py
python3.13 -I scripts/parquet-timestamp-scalar-codecs-oracle/check.py
python3.13 -I scripts/parquet-timestamp-all-dictionary-v1-oracle/check.py
python3.13 -I scripts/parquet-timestamp-snappy-oracle/check.py
```
