# Checked physical leaves of a canonical Parquet Tree

`Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical` opens canonical
LIST and Struct declarations with BOOLEAN, signed INT32, signed INT64 and
unannotated opaque BYTE_ARRAY leaves. Its decoder kind belongs to the
native Parquet profile. The existing signed and mixed Tree entry points
retain their previous admission, and recursive Arrow IPC uses its
existing logical kinds.

`openFile` compiles the checked original snapshot. Footer validation
refuses duplicate sibling names and mismatches between the positional
schema leaves and row-group column paths or physical types. The
compiler retains the original typed and raw footer declarations in
preorder. `bindLeaf` uses the compiled column at that ordinal and binds it
to the corresponding original group and column chunk. A bound leaf
retains its full path, definition steps, repetition thresholds and
physical type. `BoundLeaf.declaration` and `BoundLeaf.original_column`
relate those selections to the original footer records and native extent.

`readGroupLeaves` checks the group width, row and slot caps, binds all
columns in physical order, then reads the original payloads in the same
order. It returns each original decoder observation and success witness.
The first reached error retains its existing typed cause and address.
`GroupLeaves.column_at` relates the result list to the compiled column
ordinals. A later group refusal leaves previously returned groups valid.

The BOOLEAN and signed cases use the existing mixed carriers.
BYTE_ARRAY uses the shared PlainLeaf level scanner and bounded
unindexed UNCOMPRESSED PLAIN V1/V2 decoder. `CheckedLeaf.wire` supplies the
constructor-specific decoder witness. For BYTE_ARRAY,
`Carrier.byteArray_payload` gives the original file span and the ordered
opaque values for the defined slots. `ByteArray.PayloadWire.value_at`
locates each original length prefix and octet slice, including an empty
slice for a present zero-length value. The profile ends at checked
leaf observations.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-physical-tree-oracle/Axioms.lean
python3 scripts/parquet-recursive-physical-tree-oracle/check.py
~~~

Genuine PyArrow V1/V2 fixtures place the four physical kinds in the same
nullable Struct and LIST tree. The oracle checks physical ordinals,
original pages and value bytes independently, including null and empty
lists, absent and empty binary values, false and null, and signed extrema.
Labeled footer controls cover duplicate and mismatched paths. Late CRC
controls in the second group compare reached binary and signed errors
while checking the first group's original observations.

[Fixture pins](../../scripts/parquet-recursive-physical-tree-oracle/fixtures.json)
