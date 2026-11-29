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

## Native row-group reconstruction

`Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows` builds
positional Struct and LIST cells using the same occurrence join as the
signed and BOOLEAN readers. It uses the original schema widths and row,
column and slot budgets. Its native leaf payload holds an opaque byte
string, a Boolean or an exact signed word. Null containers and leaves
are represented by absent cells. An empty LIST is present with zero
elements. Present empty binary is a leaf containing zero octets.

`readGroupChecked` returns the original checked leaves, the explicit
footer row count and the reconstructed observations.
`project_exact` recovers every original typed atom in column and slot
order, including both level axes. The original per-leaf decoder wire
and binary length-span proofs remain available on the result's checked
inputs. An admitted zero-row group returns a zero count and an empty
row list. A schema-only file opens with zero group ordinals.

The leaf and join errors both carry the requested group ordinal.
Original leaf binding and decoding must finish before the topology
join. `join_failure` ties shared conflicts to the reached original
assembler result, and `original_boundary` resolves each location to
an original page and slot or the exclusive original chunk end. Group
reads are independent against the same immutable snapshot.

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-physical-rows-oracle/Axioms.lean
python3 scripts/parquet-recursive-physical-rows-oracle/check.py
~~~

The oracle reuses the pinned genuine PyArrow V1/V2 sources and compares
each full nested row and typed projection. A genuine schema-only
source and labeled physical V2 zero-row group check explicit counts.
Labeled late controls preserve the first group and distinguish a
binary CRC failure from an independently valid leaf stream with a
shared null/empty LIST disagreement. A combined control checks leaf
failure precedence.

[Row fixture pins](../../scripts/parquet-recursive-physical-rows-oracle/fixtures.json)
