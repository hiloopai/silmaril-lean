# Nullable Parquet TIMESTAMP V2 dictionaries with LZ4_RAW

[Required V2 dictionary profile](parquet-timestamp-required-lz4-dictionary-v2.md)

`Timestamp.Leaf.Lz4Raw.Dictionary.V2` selects one flat nullable modern INT64
TIMESTAMP at its serialized schema-node ordinal. Each selected chunk uses
codec 7 and one leading PLAIN dictionary, then RLE_DICTIONARY Data Pages V2.
A first PLAIN data page starts a terminal fallback suffix. The reader retains
the original signed ticks, nulls and group order. Arrow uses the declared
millisecond, microsecond or nanosecond unit and annotates adjusted ticks with
`UTC`. Local ticks have an absent timezone. Admission reuses evidence for the
exact snapshot, leaf and modern footer annotation, including for schema-only
input. V1 and required leaves have their own entry points.
[Reader definitions](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V2/Defs.lean) ·
[V1 dictionary profile](parquet-timestamp-lz4-dictionary.md) ·
[Parquet 2.14.0 page and encoding definitions](https://github.com/apache/parquet-format/tree/04d56f291ff963e98bc37ab8100e2fc133ff583c)

Each reached frame verifies its original stored extent and any CRC. The flat
layout requires zero repetition bytes. The declared definition prefix is
raw, must fit both body extents and the level limit, and must yield one bit
per slot under the Hybrid level decoder. The page's row and null counts
must agree with that mask. The exact remaining value suffix is one LZ4_RAW
block when `is_compressed` is true or omitted. A false flag requires equal
stored and expanded extents and passes the literal suffix to the value
decoder. References use a width-prefixed Hybrid stream and checked
chunk-local lookups. PLAIN uses one signed word per present slot.
[Shared scalar preparation](../../../Silmaril/Formats/Parquet/ScalarPage/Defs.lean) ·
[Dictionary index laws](../../../Silmaril/Formats/Parquet/DictionaryIndex/Thms.lean) ·
[LZ4_RAW wire definition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4_raw)

Before dictionary or data-body expansion the reader checks the exact stored
chunk span and cumulative advertised expanded bodies, including the
dictionary. It debits the expanded index byte count, including the width
byte, and the present index count across reference pages in original order.
PLAIN pages use the expanded-body budget. The definition mask must match
the advertised present count before the index decoder allocates values.
The shared dictionary adapter checks the entry count and stored and expanded
byte bounds before expansion. Defaults are 64 MiB each for stored chunks
and total expanded bodies, 16 MiB and 1,048,576 indices per chunk, and 8 MiB
and 1,048,576 dictionary entries. Shared per-page caps also apply.

Header framing refusals retain the original page ordinal and absolute header
offset. The V2 route recovers them with a bounded header-only replay on
framing failure. Checks on admitted frames already have those locations.
Events return the earlier complete groups and the indexed failing group.
IPC requires source EOS and applies the shared file, group, row and output
bounds. `openLeaf_wire`, `checkGroup_wire`, `body_wire` and `data_wire`
connect the retained leaf to the exact frames, mask, suffix and signed
words. The reference case ties its index charges to the decoded suffix
length and checked present count. `readGroup_wire`, `readBound_reference`
and `convert_readback` preserve typed nullable observations and batch order.
[Profile laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/Lz4Raw/Dictionary/V2/Thms.lean)

## Verification

Pinned CPython 3.13.5 and PyArrow 26.0.1 produce three genuine codec-7 carriers
with original literal and compressed dictionary value suffixes and genuine
compressed and literal PLAIN fallback pages. Thrift 0.25.0 and liblz4 1.10.0
independently inspect the original footer annotations, page offsets, CRCs,
raw definitions, flags, and exact signed words. PyArrow reads back emitted
V5 IPC under all three units, including local and UTC-adjusted descriptors.
The schema-only carrier is genuine. The separately labeled
`header_omitted_true` control removes only the explicit true flag from one
compressed page header and adjusts the footer extents. Its stored body bytes
are identical.

Labeled edits cover invalid and inconsistent counts, wrong flag type, false
on compressed and true on literal bytes, impossible definition extents,
nonempty repetition, malformed definitions, CRC, an out-of-range reference,
wrong expanded size and a return to references after fallback. A native
multipage control separately reaches the cumulative byte and index count
caps after an earlier reference page fits. The native tests check V1
admission and cross-version refusals, converted-only and required rejection,
the earlier Events group and original IPC source errors. The fixture manifest
pins synthetic bytes under the repository's MIT license. A genuine literal
carrier and a header-count edit are bundled for the offline native regression.
[Oracle and labeled edits](../../../scripts/parquet-timestamp-lz4-dictionary-v2-oracle/check.py) ·
[Fixture hashes](../../../scripts/parquet-timestamp-lz4-dictionary-v2-oracle/fixtures.json) ·
[Wheel pins](../../../tests/formats/columnar-timestamp-wire/requirements.txt) ·
[liblz4 pin](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0)

```sh
targets='+Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms parquet-timestamp-lz4-dictionary-v2-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-timestamp-lz4-dictionary-v2-oracle/Axioms.lean
python3.13 -I scripts/parquet-timestamp-lz4-dictionary-v2-oracle/check.py
```
