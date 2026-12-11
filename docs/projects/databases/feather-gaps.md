# Feather coverage gaps against the pinned IDLs

This map compares the relations on `main` with the pinned sources. It is a
planning note, not a coverage claim. The coverage table in
[`feather-relation.md`](feather-relation.md) lists what is proved.

Pins: Feather V1 is Arrow 0.16.0
[`feather.fbs`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.fbs)
and
[`feather.cc`](https://github.com/apache/arrow/blob/05b0e4d30b8d6d09b071d7393d1c592573eabc6b/cpp/src/arrow/ipc/feather.cc).
Feather V2 is Arrow Columnar 1.5 / IPC V5
([`Schema.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs),
[`Message.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs),
[`File.fbs`](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)).

## The carrier constraint

Both version points relate bytes to `V2.FlatTable`. Its cells are
`Arrow.Body.Value`, which has only `int32` and `utf8`. Any type beyond these
needs new cell values. That is a change to the shared carrier, and it must be
coordinated with the full-release audit (43919c45) and the other Arrow
carriers, not forked per format. The repository already has richer carriers:

* `Arrow.MixedFlat.Events.Cell` adds binary-view and utf8-view cells;
* `Arrow.RecursiveSchema.Batch.Rows.Value` adds `boolean`, `int64`, `struct`
  and `list`;
* `Arrow.Metadata.FieldType` adds `date` and `timestamp` fields, and
  `Arrow.DateValues` and `Arrow.TimestampBatch` give their values.

Until one shared carrier covers these, the Feather points can admit new
physical layouts only when they project to `int32` or `utf8`, as V1 CATEGORY
does.

## Feather V1 (`feather.fbs` `Type` and `TypeMetadata`)

| IDL item | State on `main` or open PR | Blocker |
|---|---|---|
| `INT32`, `UTF8` PLAIN, nullable | Proof (`V1.Plain`) | — |
| `INT8`, `INT16`, `INT64` | Modelled in metadata; CATEGORY indices (#9621); physical fixed-width layer to Lean `IntN` scalars (#9631) | carrier cells for the table view |
| `UINT8`–`UINT64` | Physical fixed-width layer to Lean `UIntN` scalars (#9631); not admitted as CATEGORY indices | carrier cells; no upstream evidence yet for unsigned indices |
| `BOOL`, `FLOAT`, `DOUBLE` | Physical fixed-width layer (`V1.Fixed`, #9636): bit-packed `BOOL`, exact IEEE 754 bit patterns | carrier cells |
| `BINARY` | Physical variable-width layer to raw bytes (`V1.Binary`, #9644), sharing the `UTF8` offsets and buffers as `feather.cc` does (`is_binary_like`); no UTF-8 validation | binary carrier cells |
| `LARGE_UTF8`, `LARGE_BINARY` | Same physical layer at offset width 8 (`is_large_binary_like`): signed 64-bit offsets read at full width; `LARGE_UTF8` slots must be UTF-8, `LARGE_BINARY` slots are raw bytes. Metadata stays 32-bit-framed (`uint32` length trailer, 32-bit FlatBuffers `uoffset`s) | carrier cells; no fixture past 4 GiB (mutations exercise wide and negative offsets) |
| `CATEGORY` (`CategoryMetadata`) with `utf8` levels | Proof (`V1.Category`), signed index widths in #9621; physical indices, levels and metadata next to fixed-width and variable-width columns (`V1.Physical`) | — |
| CATEGORY with null levels or non-`utf8` levels | Not admitted | carrier cells for other level types |
| `TIMESTAMP` / `DATE` / `TIME` metadata | Metadata (`Kind.temporal`) and raw stored integers in `V1.Physical`, writer's stored types (`INT64`, `INT32`, `INT32`) and `time32` units; no logical conversion | temporal carrier for logical values |
| `Encoding.DICTIONARY` on a PrimitiveArray | Not admitted by any profile | no pinned writer emits it; layout to be confirmed from `feather.cc` |
| Explicit `NONE` union tag | Admitted by the CATEGORY-capable relation (#9630) and the mixed physical layer (`V1.Physical`); not by the PLAIN and INT32 subprofiles or the single-kind `V1.Fixed` and `V1.Binary` layers | — |

## Feather V2 (IPC V5)

| Item | State on `main` | Blocker |
|---|---|---|
| Flat `Int32`/`Utf8` with nulls, uncompressed, LZ4_FRAME, ZSTD, per-record codecs | Proof | — |
| Dictionary-encoded fields (`DictionaryBatch`, deltas) | Not admitted | the Arrow dictionary layer is index- and reader-centric. A declarative dictionary whole-file relation is needed before Feather can compose it |
| Other primitive types, temporal types, binary | Not admitted | carrier cells |
| Nested types | Not admitted | nested carrier (RecursiveSchema values) |
| Schema features, custom metadata | Not admitted | — |

## Suggested order

1. Agree on a shared cell carrier that extends `Arrow.Body.Value` with the
   integer widths, `bool`, floats and binary. This unblocks the most V1 and V2
   rows at once.
2. Using that carrier, widen the V1 PLAIN profile to every fixed-width `Type`.
   Those layouts differ only in width.
3. Add V1 `TIMESTAMP` / `DATE` / `TIME` metadata on a temporal carrier shared
   with `Arrow.TimestampBatch` and `Arrow.DateValues`.
4. Write a declarative V2 dictionary file relation, then compose it into the
   V2 point.

None of these steps makes a full-coverage claim before the pinned releases'
types, layouts and metadata are all accounted for.
