# Mixed-codec Parquet TIMESTAMP V2 with LZ4_RAW dictionaries

`Timestamp.Leaf.MixedCodec.V2.WithLz4Raw` selects one flat required or
nullable modern INT64 TIMESTAMP leaf by its original serialized schema
ordinal. It reads that column's codec independently in each original
footer group. Codec 7 uses the existing required or nullable LZ4_RAW
V2 dictionary reader, with at least one RLE_DICTIONARY data page and
optional terminal PLAIN fallback. The other codec branches invoke the
existing four-codec V2 dispatcher with its original admission. The
opt-in entry point is `convert`, and `trace` exposes the typed
fallible Events observation before IPC.
[Definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/MixedCodec/V2/WithLz4Raw/Defs.lean) ·
[Four-codec V2 dispatcher](parquet-timestamp-mixed-codec-v2-uncompressed.md)

## TIMESTAMP read routes

| Landed route | Scope |
| --- | --- |
| `ScalarDispatch` and the selected scalar codec profiles | Dictionary-free PLAIN, DELTA_BINARY_PACKED and BYTE_STREAM_SPLIT under the standard codec/encoding admission. Named LZ4_RAW scalar entry points admit modern nullable or required PLAIN V1/V2. |
| Standalone dictionary and fallback readers | Strict per-codec readers include uncompressed, Snappy, GZIP and Zstandard. Modern nullable and required LZ4_RAW V1/V2 admit one leading PLAIN dictionary, RLE_DICTIONARY data and an optional terminal PLAIN suffix. |
| `MixedCodec.V2`, `WithSnappy`, `WithUncompressed` | Per-group V2 dispatch starts with GZIP and Zstandard then adds Snappy and uncompressed through explicit entry points. The strict dispatchers admit PLAIN, dictionary-only or terminal fallback under their own rules. |
| `ScalarAndDictionary` and its `WithV1` and `AllCodecs` entry points | Per-group dispatch between scalar and dictionary profiles for codec IDs 0, 1, 2 and 6. The latter entry points add specific V1 dictionary admissions. |
| `MixedCodec.V2.WithLz4Raw` | The four-codec V2 dispatcher with an additional codec-7 V2 dictionary/fallback branch. |
| [`MixedCodec.V2.WithLz4Raw.WithPlain`](parquet-timestamp-mixed-codec-v2-lz4-plain.md) | Opt-in codec-7 V2 dictionary-free PLAIN alongside the dictionary and other codec branches. |

[Scalar dispatch](parquet-timestamp-scalar-dispatch.md) ·
[Nullable LZ4_RAW PLAIN](parquet-timestamp-lz4-raw.md) ·
[Required LZ4_RAW PLAIN](parquet-timestamp-required-lz4-raw.md) ·
[Nullable V2 dictionaries](parquet-timestamp-lz4-dictionary-v2.md) ·
[Required V2 dictionaries](parquet-timestamp-required-lz4-dictionary-v2.md) ·
[Scalar and dictionary dispatch](parquet-timestamp-scalar-dictionary.md) ·
[V1 dictionary extensions](parquet-timestamp-all-dictionary-v1.md)

The base, nullable LZ4_RAW and required LZ4_RAW profiles retain independent
limits. The LZ4_RAW readers admit the actual chunk, validate original
frame intervals and stored CRCs, bound expanded bodies and dictionaries,
and check exact flag-selected payload, level and index extents. A required
leaf has empty level spans. The chunk-wide index budget charges the
expanded reference stream and the reference count according to the
selected strict reader.

`openLeaf_wire` identifies the original annotation and snapshot.
`selectedCodec_original` identifies the selected footer column for the
reached group. The agreement laws preserve the actual strict decoder's
success or complete nested error, and `readGroup_wire` gives the
chosen reader's witness on the same selection. Together with the strict
LZ4_RAW group and page laws, this accounts for the CRC, frame offsets
and signed ticks. `trace_first_error` and `trace_lz4Raw_page_error`
retain every complete preceding group and the original failure location.
`convert_first_error` gives source failure precedence over output
admission. After source EOS, `convert_readback` preserves the original
descriptor and one batch per original group.
[Public laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/MixedCodec/V2/WithLz4Raw/Thms.lean)

## Independent evidence

Pinned CPython 3.13.5, PyArrow 26.0.1, Thrift 0.25.0 and liblz4 1.10.0
generate and separately inspect the original uncompressed and LZ4_RAW
producers. The labeled assemblies copy entire original column chunks
in selected codec order `0, 7, 0` and relocate footer positions.
The decoy, preceding the selected column, has the opposite codec in
each group. The files exercise nullable UTC nanoseconds and required
local microseconds with signed endpoints, dictionary references and
terminal fallback. Thrift checks identical original frames and payloads.
PyArrow reads the assembled selected ticks and the generated Arrow V5
IPC group cuts, descriptors and EOS.

The labeled controls include a codec-0 dictionary group relabeled as
codec 7, a genuine codec-7 V1 group spliced after a valid group, and
two corrupt stored CRCs in one LZ4_RAW chunk. They check typed original
positions, the completed Events prefix and source-error precedence.
Separate limits exercise all three budget selections. The old four-codec
reader is checked on codec 7 and on byte-identical IPC for a codec-0 file.
The offline regression bundles one assembly and its wrong-codec edit.
[Comparator and mutations](../../../scripts/parquet-timestamp-mixed-codec-v2-lz4-oracle/check.py) ·
[Fixture SHA-256 hashes](../../../scripts/parquet-timestamp-mixed-codec-v2-lz4-oracle/fixtures.json) ·
[Runtime regression](../../../tools/parquet-timestamp-mixed-codec-v2-lz4/ParquetTimestampMixedCodecV2Lz4Regression.lean) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms parquet-timestamp-mixed-codec-v2-lz4-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-mixed-codec-v2-lz4-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-mixed-codec-v2-lz4-oracle/check.py
```
