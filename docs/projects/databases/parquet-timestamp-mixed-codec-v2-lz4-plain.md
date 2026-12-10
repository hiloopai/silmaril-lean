# Mixed-codec Parquet TIMESTAMP V2 with LZ4_RAW PLAIN

The [route inventory](parquet-timestamp-mixed-codec-v2-lz4.md) identifies
standalone modern LZ4_RAW PLAIN and mixed LZ4_RAW V2
dictionary/fallback entry points. `Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain`
fills the scalar gap for that same mixed V2 reader. The opt-in entry
points are `readGroup`, `trace` and `convert` in this namespace.
[Definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/MixedCodec/V2/WithLz4Raw/WithPlain/Defs.lean)

The reader binds one original flat required or nullable INT64
TIMESTAMP leaf with a modern annotation. It uses that leaf's
serialized ordinal to select the original column in each footer group.
A selected codec-7 column with no dictionary offset uses the strict PLAIN
profile for the original repetition. That profile checks the selected
column's admitted encodings, offsets, extents and row count. The page
reader requires V2 at each reached frame and checks PLAIN and any stored
CRC before preparing the value section. The resolved flag selects an
exact LZ4_RAW block or exact literal bytes. Required pages use empty
level spans, and nullable pages use the original checked definition
mask. The PLAIN decoder consumes one signed word per present slot.
The other selected columns use the existing mixed reader, including
its codec-7 V2 dictionary and terminal PLAIN fallback path.
[Nullable standalone PLAIN](parquet-timestamp-lz4-raw.md) ·
[Required standalone PLAIN](parquet-timestamp-required-lz4-raw.md) ·
[Mixed V2 dictionary admission](parquet-timestamp-mixed-codec-v2-lz4.md)

The new branch has independent stored and expanded page byte caps,
defaulting to 16 MiB each, that tighten the common page bounds. The
common frame, row and level limits also apply. Each other branch uses
its established limits. Chunk framing and row admission precede page
reads. A framing refusal reports the original page ordinal and offset.
After admission, the group reports the first reached page failure in
frame order. A later group failure preserves all earlier complete
Events batches and precedes IPC writer checks.

`readPlainGroup_wire` yields the original selected column, codec 7,
checked V2 frame chain and exact PLAIN evidence for each page, with the
original validities, signed ticks and row count. Compose it with
`ScalarDispatch.checkGroupWith_exact` for the original frame extents.
The `readPlainGroup_first_page_error` law identifies the reached frame
whose typed cause is retained. The mixed route laws preserve the
selected branch and source order through EOS or the first indexed
failure, and `convert_readback` retains the exact selected descriptor
and one batch per original group. The new entry points are separate
from the dictionary-only selection for codec 7.
[Public laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/MixedCodec/V2/WithLz4Raw/WithPlain/Thms.lean)

## Independent evidence

CPython 3.13.5, PyArrow 26.0.1, Thrift 0.25.0 and liblz4 1.10.0
independently check the original producers. Two labeled assemblies
copy entire original column chunks and relocate footer offsets.
Each file includes uncompressed PLAIN, literal and compressed LZ4_RAW
PLAIN, and LZ4_RAW dictionary fallback. The selected leaves are required
local microseconds and nullable UTC nanoseconds, with signed INT64
endpoints. Thrift checks frame identity, encoding, extent and CRC.
PyArrow checks the original assembled Parquet groups and the emitted
Arrow V5 IPC, including the original descriptor, signed ticks, batch
cuts and EOS.

Labeled controls exercise a raw block with a trailing byte and repaired
CRC, a late malformed header, competing page CRC failures, and genuine
V1 or DELTA_BINARY_PACKED groups spliced after a valid group. Budget
controls check exact acceptance, one-under rejection and independence
from the dictionary path. The prior mixed entry point still refuses
a codec-7 dictionary-free group, and a predecessor assembly emits
byte-identical IPC through either entry point. The offline regression
bundles one assembly and its competing-CRC edit.
[Oracle and labels](../../../scripts/parquet-timestamp-mixed-codec-v2-lz4-plain-oracle/check.py) ·
[Fixture hashes](../../../scripts/parquet-timestamp-mixed-codec-v2-lz4-plain-oracle/fixtures.json) ·
[Native regression](../../../tools/parquet-timestamp-mixed-codec-v2-lz4-plain/ParquetTimestampMixedLz4PlainRegression.lean) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Thms parquet-timestamp-mixed-lz4-plain-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-mixed-codec-v2-lz4-plain-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-mixed-codec-v2-lz4-plain-oracle/check.py
```
