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

## Recursive Arrow Events

`Mixed.Rows.Events.read` opens the same mixed Tree declaration and
publishes the checked groups through the common recursive Arrow
Events reader. Recursive fields keep their names, order, nullability
and children. The abstract kind includes Boolean alongside the
original signed and container kinds. The shared logical value stores
a Boolean as `Bool`, so a present `false` remains distinct from null.
The signed V5 wire declaration still uses its original kind and
cannot type a present Boolean. This slice has no binary IPC adapter
for the mixed declaration.

Each completed batch erases to the exact checked native group
observation at its original ordinal. The group carries the original
per-leaf wire witnesses and exact reprojection from the native
mixed reader. A physical zero-row group emits a batch of length zero.
A schema-only file yields the declaration followed by EOS. A reached
group failure ends the stream with its original leaf or join cause and
the exact preceding batches.

`readProjected` applies the existing positional Arrow projection after
the native reads. Reordering and duplicate positions give exactly those
declared fields and cells in the requested order. An empty selection
retains each batch's row count. The common `EventStream.Equivalent`
still compares declarations, flattened ordered rows and termination.
The batch-level wire theorem also retains original group boundaries.

The Events oracle reuses the genuine V1 and V2 inputs and both pinned
late refusals. PyArrow provides the declarations and ordered rows for
six views. A genuine schema-only carrier and a labeled V2 reframe with
a physical zero-row group exercise the two empty cases. PyArrow's
zero-row writer output for this schema has no pages, so the reframe
uses an explicit zero-slot page per column.
[Events fixture pins](../../scripts/parquet-recursive-mixed-events-oracle/fixtures.json)

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-events-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-events-oracle/check.py
~~~

## Strict Arrow V5 IPC

`Tree.Mixed.Rows.Events.ToIpc.convert` reads and validates every original
leaf through Mixed Rows Events, applies the ordered top-level selection,
then uses the common recursive Events emitter for strict uncompressed
V5 IPC. It inherits the mixed reader's BOOLEAN and signed INT32/INT64
admission. The default selection is the full declaration. A positional
view can reorder or repeat fields, select a subset, or produce a
zero-width stream with the original row counts.
[Recursive writer](arrow-recursive-stream-writer.md#mixed-boolean-and-signed-leaves)

`convert_readback` binds each output batch to the corresponding checked
native row group and its exact projected observation. The group result
retains the original typed leaf projection and physical witnesses. The
strict reader recovers the exact selected schema and ordered batches,
including any physical zero-row group, through the EOS at the end of
the carrier. Schema-only input yields the selected schema and EOS.

`convert_group_failure` ties the returned typed leaf or join cause to
the first refused original group and the exact selected prefix.
`convert_source_error` applies at all target limits, including when no
writer budget remains. `convert_writer_error` requires completed
source EOS and preserves the original writer cause.

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-to-ipc-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-to-ipc-oracle/check.py
~~~

The oracle reuses genuine PyArrow V1 and V2 files, a genuine schema-only
file and the labeled physical zero-row reframe. Across seven original
row groups and 20 output streams, it verifies the selected
declarations, typed positional observations, metadata, validity and
packed Boolean bytes, signed words, batch counts and exact EOS using
PyArrow and independent wire inspection. The existing late Boolean CRC
and shared Struct-presence controls keep their original causes and
selected prefixes under normal and exhausted target limits. The
unsupported declaration and six writer refusals check the two sides
of the source-first contract.
[Fixture pins](../../scripts/parquet-recursive-mixed-to-ipc-oracle/fixtures.json)
