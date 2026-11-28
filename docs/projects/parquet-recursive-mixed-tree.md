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

## Next integration

The next slice is to parameterize the existing Tree occurrence
tapes and leaf projection by the mixed value type. The shared
traversal can then compare markers and occurrence boundaries
on common repetition and definition axes. That slice can prove
exact per-leaf Boolean and signed reprojection against these
checked observations and certify original addressed topology
refusals. The present API exposes the complete checked group
leaves for that join. Existing signed rows, Arrow IPC and writers
continue to use their signed declarations.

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
