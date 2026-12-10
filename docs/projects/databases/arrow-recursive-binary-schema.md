# Recursive Arrow V5 Binary schema frames

`Silmaril.Formats.Arrow.RecursiveSchema.Binary` reads the first modern,
little-endian Arrow V5 Schema frame. It admits the canonical Binary
discriminator used by the existing flat Binary reader for signed 32-bit
offsets, together with Boolean, signed Int32 and Int64, Struct, and List.
The same abstract kind describes opaque byte strings in Physical Tree
Parquet Events.

The profile shares the FlatBuffer Field checker and the bounded recursive
vector traversal. Every admitted Field retains its original name,
nullability, type, and child positions. A Binary or Boolean leaf has no
children. Struct retains its original order, and List has one child.
Depth and total field-occurrence budgets apply to all descendants.

`readFrame_wire` certifies the modern envelope, exact original padded
metadata slice, and its end offset. `readMessage_iff` relates that
metadata to the ordered schema witness in both directions.
`field_tag` identifies the discriminator at each original Field table.
The recursive witness retains its original vector offsets and checked
child extent.

This module supplies schema admission. The checked
[Binary batch profile](arrow-recursive-binary-batch.md) opts into a separate
layout capability. Existing signed and Boolean/signed IPC kinds keep their
admitted Field tags and batch layouts. The Binary schema reader checks the initial metadata extent
and returns its end cursor. LargeBinary, BinaryView, fixed-size binary,
UTF-8, dictionaries, and extension metadata receive typed refusals.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Binary.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-binary-schema-oracle/Axioms.lean
python3 scripts/arrow-recursive-binary-schema-oracle/check.py
~~~

Pinned genuine PyArrow inputs include nested Binary under List and
Struct, required and nullable Binary children, and Boolean and signed
siblings. An independent FlatBuffer inspection checks every original
element offset, Field table, type tag, and child vector. The oracle
also checks schema-only and empty-declaration carriers, the exact
cursor before a later RecordBatch, and typed refusals for unsupported
layouts, metadata edits, and exhausted budgets.

[Fixture pins](../../../scripts/arrow-recursive-binary-schema-oracle/fixtures.json)
