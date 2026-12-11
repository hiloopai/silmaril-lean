# Checked recursive Arrow IPC V5 RecordBatch layout

`Arrow.RecursiveSchema.Batch.readFirst` binds the original framed
[recursive schema](arrow-recursive-schema.md) to its first RecordBatch.
`readFrame` can check a subsequent RecordBatch against the same schema at
the returned cursor. The planner consumes one FieldNode per field and the
field's own buffer descriptors before visiting its children in schema order.
It requires exact consumption of both descriptor vectors.
[Arrow 26.0.1 Message IDL](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs) ·
[Arrow 26.0.1 IPC format](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst)

Each root uses the batch row count. A Struct has a validity region and each
child uses the Struct length. A List has validity and signed little-endian
INT32 offsets. The first offset must be zero and all `length + 1` logical
offsets must be nonnegative and nondecreasing, including those under null
parents. The original final word determines the required length of its
single child. The declared offsets region may contain additional bytes, as
in a genuine sliced empty PyArrow batch. An INT32 or INT64 leaf has validity
and an exact four- or eight-byte value region per slot.

The planner checks descriptor alignment, ordering, and containment in the
declared body. Padding between and after regions is allowed. It bounds each
declared null count by its node length and checks bitmap availability and
extent. Actual bitmap bits, requiredness under parent nulls, and primitive
values are outside the layout observation. The per-batch slot budget counts
the sum of physical lengths across all FieldNodes. The existing IPC byte,
field, and row limits and the schema depth limit also apply. Errors identify
the original zero-based node, buffer, or List offset word where applicable.

The profile admits modern little-endian V5, uncompressed bodies, and the
original signed INT32, signed INT64, Struct and List schema types. Compression,
nonempty variadic counts, dictionaries, and unsupported metadata are typed
refusals. Batch iteration and stream EOS are caller responsibilities.

`First.wire` identifies the exact original schema metadata and batch
envelope. `Frame.wire` binds the layout to every consumed original indexed
FieldNode and Buffer, the exact body, and the slot bound.
`Frame.region_exact` gives the absolute carrier range of a checked buffer.
`OffsetPrefix.last_word` and `OffsetPrefix.window` identify the original
terminal and adjacent signed offset words. The List wire constructor ties
the terminal word to the checked child's length.

## Descriptor positions from the schema

`Arrow.RecursiveSchema.Batch.Placement.read` uses the same checked native
schema reader and returns a positional tree and the final node and buffer
ordinals. It can plan a schema-only stream. Each field's start gives the
ordinal of its FieldNode and validity descriptor, even if a later
RecordBatch uses an empty validity region. A List's signed INT32 offset
descriptor is at buffer ordinal `b + 1`. Its sole child starts at node
`n + 1` and buffer `b + 2`. A Struct has just a validity descriptor,
and a signed integer has validity followed by its value descriptor.

The plan retains the original names, nullabilities and child positions.
Erasing the ordinals yields the exact admitted declaration. The native
entry point uses the original schema limits and returns the original typed
schema refusals, including malformed child vectors and unsupported
LargeList, FixedSizeList and ListView. The in-memory `ofSchema` takes a
caller-supplied depth and checks arity.

`frame_agrees` ties every planned original node and buffer ordinal to
the checked RecordBatch partition and its exact descriptor counts.
`emit_agrees` recovers the planned schema and exact EOS from a
successful emission by the existing native schema writer. The placement
entry point reads only the schema and does not inspect a batch body.

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-batch-oracle/Axioms.lean
python3 scripts/arrow-recursive-batch-oracle/check.py
```

The pinned PyArrow producer reuses the exact four-level schema metadata from
the schema oracle. Its new populated batch includes signed endpoints,
nested Lists and Structs, and a null Struct slot. The independent comparator
checks all original node words, buffer descriptors, physical regions, and
logical List offsets. It also checks a following sliced empty batch and a
genuine two-row batch at width zero. Four genuine IPC pins and 19 labeled
edits cover 24 typed refusals and a bitmap-content control.
[Fixture pins](../../../scripts/arrow-recursive-batch-oracle/fixtures.json)

The placement oracle compares the same recursive declaration with raw node
and buffer counts, including a List in a Struct, a Struct in a List and
nested Lists. It also checks three actual Lean schema streams with PyArrow
and raw Field vectors, and verifies typed shape and limit refusals.

```sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-placement-oracle/Axioms.lean
python3 scripts/arrow-recursive-placement-oracle/check.py
```

[Placement fixture pins](../../../scripts/arrow-recursive-placement-oracle/fixtures.json) ·
[Schema writer fixture pins](../../../scripts/arrow-recursive-schema-writer-oracle/fixtures.json)

## Mixed signed and Boolean batch reads

`Arrow.RecursiveSchema.Batch.Rows.readFirstFor LogicalKind` admits a V5
Schema with BOOLEAN, signed INT32 and INT64, Struct and List. It reads the
first original RecordBatch and yields typed logical rows and a checked
frame. For another batch, use `Batch.readFrame` with the returned
declaration and original next cursor, then `Batch.Rows.decode`.

The same preorder walk checks every original FieldNode and Buffer,
including the Boolean leaf's validity and value descriptors. The
Boolean value descriptor has exactly `(length + 7) / 8` bytes, with
one LSB-first bit per physical slot. Validity is checked independently
against the declared null count. Ancestor visibility determines which
slots contribute to logical rows. A visible valid false value yields
`some (.boolean false)`, and a visible invalid slot yields null.
A zero-row Boolean column has a zero-byte value descriptor.

`Rows.readFirstFor_wire` and `Rows.decode_wire` bind the typed logical
rows to the original physical columns, including all List windows and
nested Struct positions. `First.wire` and `Frame.wire` retain the checked
schema, envelope, exact descriptor vectors and slot bound.
`Semantics.ObservationWire.packed_boolean_at` identifies the original
absolute carrier bit of a checked Boolean slot. The original signed
entry points still admit the signed wire declaration. Mixed support
covers uncompressed schema and batch reads, with record iteration and
EOS checked by the caller.

The pinned oracle compares genuine PyArrow metadata, node words, buffer
regions, packed bits and typed rows. The populated carrier includes
Boolean spans longer than one byte, true and false beside null, signed
extrema, nullable Structs and null and empty Lists. It is followed by
an explicit zero-row batch. Typed controls exercise Boolean descriptor
extents, node length, null count, the slot limit, schema-only EOS and
the original signed admission. The edited later null count leaves the
original first frame intact.
[Fixture pins](../../../scripts/arrow-recursive-boolean-batch-oracle/fixtures.json)

~~~sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-boolean-batch-oracle/Axioms.lean
python3 scripts/arrow-recursive-boolean-batch-oracle/check.py
~~~
