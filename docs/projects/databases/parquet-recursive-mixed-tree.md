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
[Fixture pins](../../../scripts/parquet-recursive-mixed-tree-oracle/fixtures.json)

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
[Row oracle pins](../../../scripts/parquet-recursive-mixed-rows-oracle/fixtures.json)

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
[Events fixture pins](../../../scripts/parquet-recursive-mixed-events-oracle/fixtures.json)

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
[Fixture pins](../../../scripts/parquet-recursive-mixed-to-ipc-oracle/fixtures.json)

## Checked native writer

`Tree.Mixed.Writer.emit` takes one explicit canonical recursive Arrow
declaration and a list of ordered typed group observations. It uses the
signed Tree writer's schema preflight, slot projection, page assembly
and Compact footer. The output profile is unindexed UNCOMPRESSED
PLAIN Data Page V1. Each input group has one physical group with one
page per leaf, including an explicit zero-row group. An input with a
nonempty declaration and zero groups emits a schema-only file. Missing
and duplicate names, empty root declarations, invalid field arities,
required nulls, and reached budget failures have typed errors.

BOOLEAN uses physical type 0 in the schema and column metadata. The page
carries the original projection's repetition and definition counts.
Zero-width level sections have no bytes. The value suffix uses
`Plain.encodeBoolean` on the present Boolean values in leaf slot order.
False contributes a clear bit. Null slots and slots hidden by a null
ancestor contribute no bit. The encoder packs LSB first and clears the
unused high bits of the last byte.

`boolean_column` binds the BOOLEAN tag, original projected values and
exact suffix. `emit_wire` carries the checked construction and readback
of the output file. The readback checks the exact compiled declaration,
footer and group count. `GroupsReadback.group_at` and
`GroupReadback.original_group` give each corresponding
`Mixed.Rows.readGroupChecked` result, the identical logical observation,
the original typed level/value trace, and footer leaf order.

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-writer-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-writer-oracle/check.py
~~~

The pinned oracle uses genuine PyArrow V1 and V2 mixed files and a
schema-only file as native input. The writer re-emits the checked rows,
including a case with an explicit zero-row group, an all-null Boolean
page in a populated group, and both CRC settings. PyArrow reads the
original declaration and ordered rows, and independent wire inspection
checks the physical tags, exact frame extents, level values, PLAIN
Boolean bytes and signed words. The tests also exercise the exact
two-byte bound for nine Boolean values and typed source-observation,
schema and resource refusals.
[Fixture pins](../../../scripts/parquet-recursive-mixed-writer-oracle/fixtures.json)

## Strict Arrow V5 IPC import

`Tree.Mixed.Writer.FromIpc.convert` imports uncompressed strict Arrow
V5 IPC over the mixed BOOLEAN, INT32, INT64, List and Struct declarations.
The mixed reader checks every original source field and frame through
exact EOS before target admission. The shared Arrow Events projection
selects top-level positions and retains each completed batch and its
explicit row count. The mixed native writer emits one physical group per
batch, including an explicit zero-row batch. An admitted schema-only
stream emits a schema-only file. The output profile is unindexed
UNCOMPRESSED PLAIN V1.

The writer checks the selected declaration as supplied. An empty
selection reaches `.schema .emptyRoot` after strict source completion.
An absent selected name reaches `.schema (.missingName parent)`, and a
duplicate at a selected sibling position reaches `.schema (.duplicate path)`.
This also applies to repeating a top-level position. A subset or reorder
with an admitted selected declaration keeps the original names and
nested nullability. The target receives the selected observations
after the full source has been validated.

`convert_readback` binds the original cursor chain and exact EOS to the
selected schema, ordered batches and native checked results. `batch_group`
links each original IPC frame to its corresponding checked Parquet group
and exact projected typed observation. `convert_terminal_wire` preserves
the original typed cause, byte offset and exact projected completed
prefix for every view. `convert_writer_wire` requires a complete strict
source for each writer error.

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-from-ipc-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-from-ipc-oracle/check.py
~~~

The pinned PyArrow input includes true Boolean bits and nonempty list
windows under null Structs, signed extrema and multibyte Boolean spans.
The oracle checks original IPC framing, typed observations and exact
EOS, plus independent Parquet output tags, levels, packed bits, signed
values, group boundaries and footer extents. Labeled controls include a
late original Boolean null-count error, truncated EOS, trailing
bytes and an absent declaration name. A source batch limit and the
reached original errors preserve the projected prefix under exhausted
target budgets, including projections whose declarations would be
refused by the writer.
[Fixture pins](../../../scripts/parquet-recursive-mixed-from-ipc-oracle/fixtures.json)

## Observational round trips

The mixed bridge laws apply when both conversions succeed at the supplied
limits. The first leg can take an admitted top-level positional reorder
or subset, and the return leg uses the full intermediate declaration.
The IPC law uses the writer's declared native readback limits when
opening that intermediate file. The Parquet law uses the same strict
IPC profile for the intermediate export and import.

`ipc_projected` certifies the projected ordered declaration, every
complete typed batch observation, and exact EOS. `ipc_identity` recovers
the original declaration and batches. `ipc_batch_at` links the same
batch position to the independently checked frame and byte offset in
each carrier.

`parquet_projected` links each original checked group to its intermediate
IPC frame and corresponding checked returned group. The returned
native Events have the selected declarations, exact projected typed
observations and successful termination. `parquet_identity` uses the
original full declaration and groups. Counts and partitions are
preserved, including explicit zero-row batches or groups and
schema-only inputs. The laws compare logical observations and retain
each carrier's original physical witnesses. Encodings, page and frame
positions, and physical bytes hidden by nulls can differ.

Semantic IPC views may be empty or repeat a top-level position. The
Parquet target requires an admitted nonempty declaration with present,
unique sibling names, so these views can reach strict IPC EOS and
then receive a typed Parquet schema refusal. The bridge source-first
contracts continue to apply, including under exhausted target limits.
The round-trip theorems use actual success hypotheses for both legs.

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-mixed-round-trip-oracle/Axioms.lean
python3 scripts/parquet-recursive-mixed-round-trip-oracle/check.py
~~~

The oracle reuses the pinned genuine mixed Arrow and Parquet V1/V2
inputs and the labeled physical zero-row group. It checks original
and returned logical observations, nested hidden descendants, signed
extrema, packed Boolean bytes, per-group ordering and exact EOS. Typed
controls cover refused target views, late original IPC and native
failures under exhausted target limits, and budget refusals on clean
sources.
[Fixture pins](../../../scripts/parquet-recursive-mixed-round-trip-oracle/fixtures.json)
