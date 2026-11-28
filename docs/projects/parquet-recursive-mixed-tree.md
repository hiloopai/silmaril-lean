# Checked mixed BOOLEAN and signed Tree leaves

`Parquet.RecursiveSchema.Tree.Mixed.openFile` compiles a single checked
canonical LIST and Struct declaration with BOOLEAN, signed INT32 and
signed INT64 leaves. A leaf-kind parameter selects the physical
types in the existing Repeated compiler. The original signed Tree
and legacy Repeated entry points specialize the same traversal with
their existing signed kinds and admission.

Each declaration retains the original preorder ordinal and footer
item. The compiler proves physical leaf coverage and order, and that
two paths sharing an original ancestor agree through that ancestor.
The mixed leaf list preserves original column indices, complete paths,
ordered nullable and repeated sites, and exact level thresholds.

## Original group leaves

`Mixed.readGroupLeaves` checks the original group and aggregate
row, column and slot bounds. It binds all columns in original
physical order before reading any payload. A checked leaf records
its selected compiled kind and returns the original decoder's
observation and wire witness. The signed adapter uses the existing
signed scanner and retains the exact signed width. The Boolean
adapter uses the checked PLAIN decoder with the original Boolean
plan and `Option Bool` slots. A present false occupies a bit, and
the definition levels identify null leaves, null ancestors and
empty LISTs. Page, slot state and byte coordinates come from the
original carrier.

The Boolean carrier admits unindexed UNCOMPRESSED PLAIN Data Pages
V1 and V2. Each signed leaf keeps the existing signed decoder's
admission. Source errors retain the reached physical column and
the original decoder's typed cause.

## Mixed row reconstruction

`Mixed.Rows.readGroupChecked` runs that original group reader before
joining. It uses the same addressed occurrence windows and projection
as the signed Tree reader. Each descendant LIST keeps its own cursor.
The join compares shared markers and occurrence counts in schema order,
with the first participating physical column as the reference. A
topology failure retains the reached row and occurrence, original schema
site and original leaf positions. A missing occurrence can point to the
next original slot or the exclusive end of its chunk. An original leaf
failure, such as a Boolean page CRC, is returned before the join.

A successful group retains the original checked leaves in physical order
and the original row count. Reprojecting the mixed logical rows recovers
each leaf's exact ordered repetition levels, definition levels and
optional typed payloads. The original wire witnesses bind those payloads
to signed words at their declared widths or packed Boolean bits. A present
false is distinct from an absent slot. The shared container traversal
preserves null Structs and distinguishes null LISTs from empty LISTs.
Boolean admission stays with unindexed UNCOMPRESSED PLAIN V1/V2, and
this API exposes native groups.

## Verification

Genuine pinned PyArrow V1 and V2 inputs place required Boolean
and nullable signed leaves at scalar and repeated depths. The
inner Boolean and signed LISTs have independent lengths. The
oracle compares external row observations and independently
inspected raw levels and typed payload values with the original
addressed pages from the mixed adapter. It checks typed DOUBLE
and legacy signed admission refusals, column and aggregate slot
bounds, and a late original Boolean CRC failure.
[Fixture pins](../../scripts/parquet-recursive-mixed-tree-oracle/fixtures.json)

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-tree-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-tree-oracle/check.py
~~~


The mixed row oracle reuses both genuine mixed carriers and their original
leaf pins. It compares all four groups with PyArrow and checks the
reprojected typed slots and addresses against 48 independently inspected
pages. The labeled shared-presence control changes a single Boolean leaf
from a null LIST marker to an empty LIST marker. Every leaf still decodes,
and the join identifies the disagreement with the signed sibling at both
original coordinates. That control and the previously pinned late Boolean
CRC control both preserve the preceding independently read group.
[Row oracle pins](../../scripts/parquet-recursive-mixed-rows-oracle/fixtures.json)

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-rows-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-rows-oracle/check.py
~~~
