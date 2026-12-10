# Native Arrow IPC from a checked flat Parquet projection

`Parquet.FlatProjection.convert parquet ipc input ordinals` takes an
immutable Parquet carrier and a list of original zero-based physical
leaf ordinals. Successful binding uses one checked snapshot and takes
each selected field's exact name, physical kind and required or optional
layout from the footer. The projection order determines IPC field order.
A repeated ordinal is emitted again at its requested position.

Selected fields admit flat uncompressed PLAIN V1 or V2 INT32 and
BYTE_ARRAY data pages under the existing checked reader profile.
BYTE_ARRAY slots become BinaryView with their exact opaque octets.
Unselected chunks are subject to footer validation and their page bodies
are left unread. Other physical kinds can be present in the footer.
An empty projection emits row counts from the checked footer without
reading column bodies.

Source byte, total row, per-group row and field caps apply independently
of the IPC writer's limits. One complete original group becomes one
ordered RecordBatch. The checked page walk concatenates each selected
column's independent page cuts in source order. A footer with no groups
produces a schema-only stream. An admitted zero-row group produces an
explicit empty batch. The empty-group fixture frames PyArrow's zero-slot
chunks with actual V2 pages to exercise the existing reader policy.

A selected read failure returns its original group, projection position and physical
column ordinal, with the underlying decoder or framing cause. Exhaustion
precedes IPC emission, and the indexed group reader is available for
individual group reads. `bound_read_exact` relates the output columns to
the original frames and decoded slots. `convert_readback` proves exact
native V5 readback of the ordered descriptors and batches through EOS.
[Theorems][laws]

The [oracle][oracle] uses a genuine PyArrow 26.0.1 five-leaf file with
two INT32 leaves, two BYTE_ARRAY leaves and one unselected BOOLEAN leaf.
Thrift 0.25.0 checks original physical metadata, extents and page counts
including cuts `[10, 2]` and `[2, 2, 2, 2, 2, 2]` in the same group.
PyArrow checks seven actual Lean-produced IPC streams including reordered,
repeated and empty projections, a framed empty group, schema-only and
unselected damage. A selected late failure retains the exact page index
and header offset even when the writer's field cap would also refuse.

## Positional composition

`Composition.composeOrdinals [3, 0, 1, 2] [2, 1, 2]` yields
`some [1, 0, 1]`. `Composition.project` applies the same positions to
the ordered schema and batch observations. Out-of-range positions
refuse selection. `project_rowCounts` retains all original row counts
and batch boundaries, including an empty selection on an empty group.

`project_compose` assumes that the original and composed projections
both open and exhaust the same immutable source under a common column
policy. The field and total-row admission caps may differ. The proof
uses exact lookup of the same checked bindings and successful column
reads. A wider read can fail on a chunk omitted by the narrower read.
IPC field and cell policies govern downstream emission independently.
[Composition laws][composition-laws]

The [composition oracle][composition-oracle] reuses the five-leaf
producer and checks a wider source failure on an omitted damaged
column, repeated positions, an invalid position, schema-only output,
and an empty selection through `[12, 0, 6]`. A three-field and a
54-cell IPC budget each admit the composed output while refusing
the four-column output of the original successful source read.

### Direct source success

`project_compose_success` derives direct exhaustion from an admitted
direct open and a successful original read. `project_compose_of_caps`
also derives the direct open from explicit file-byte, total-row and
field caps. Both use `SameColumnPolicy`, which requires matching
snapshot, page and value limits. The three source admission caps can
differ. Repeats may make the composed projection wider than the
original, so the field cap applies to the composed list.

The [source success oracle][success-oracle] compares five direct reads
with PyArrow under exact, independently tighter admission caps. It
checks one-under file, row and field refusals, an expanded repeated
selection and a zero-width selection through an empty middle group.
The success theorem is confined to source observations.

### Complete IPC events

`Composition.Ipc.readEvents` uses the mixed V5 pull reader and returns
an observation only after exact EOS. Each observed batch contains its
explicit row count and its ordered nullable columns. BinaryView values
are compared as opaque octets. `projectEvents` selects positional
fields and columns, allowing repeats and width zero.
`projectEvents_rowCounts` preserves the entire row-count list, including
any zero-row batch at its original ordinal.

`convert_compose_events` derives direct Parquet exhaustion from the
original successful read, valid positions, the common column policy,
and the direct source caps. With independent successful checked writer
witnesses for the wide and direct IPC profiles, it identifies each
actual converter output and proves agreement of the native complete
pull observations. Each witness uses its own writer and readback caps.
[IPC event laws][ipc-event-laws]

The [IPC event oracle][ipc-event-oracle] checks both carriers independently
against PyArrow and compares their positional observations through V5 EOS.
It retains the five-leaf producer's independent page cuts and checks
schema-only, an empty middle batch, a zero-width projection, and a
five-field repeated selection from a four-field wide stream. A direct
four-field IPC cap refuses that selection after successful Parquet
exhaustion. Truncated EOS and trailing bytes refuse a complete observation.

### Positional laws for complete events

`projectEvents_id` selects every position once and recovers the full
observation. `projectEvents_comp` equates staged selection with
`composePositions` followed by a single selection. Both sides refuse
out-of-range positions. The intermediate width is checked even when a
later selection would discard that position. A successful projection
retains the original batch row counts and aligns each batch with the
selected schema.

`Ipc.Equivalent` compares two exact-EOS reads under independent limits.
It retains ordered descriptors, nullable slots and every batch boundary.
`Equivalent.project` gives the same result, including refusals, for any
position list. The [algebra oracle][algebra-oracle] reads byte-distinct
Lean and PyArrow streams of the same Parquet groups. Moving the empty
batch changes the complete observation while preserving the schema and
the ordered nonempty batches. [Algebra laws][algebra-laws]

### Ordered Scan rows

`Composition.Ipc.Rows.readRows` materializes complete native events as a
dependent `Scan.Observation`. The ordered schema labels carry the full
Arrow field descriptors. Repeated names and descriptors occupy distinct
positions. The adapter returns an ordered table without a named database
destination. Each aligned batch contributes its declared rows, even when
there are zero selected columns.

`materialize_project` states that a typed Scan projection and its raw
IPC positions produce the same schema and ordered nullable cells,
including exact BinaryView octets. Materialization concatenates batches,
so batch-sensitive equivalence implies table equivalence. The
[relational rows oracle][relational-rows-oracle] checks a schema-only
stream and a stream with the same schema and one explicit zero-row batch.
They yield the same empty relational table and different complete events.
[Relational row laws][relational-rows-laws]

### Direct Parquet and IPC table agreement

`ToScan.observeGroups` takes the ordered batch results from the checked
Parquet projection. Successful source exhaustion supplies the shape
witness for `Rows.materialize` directly. The observer uses the selected
descriptors, each group's explicit row count, and the existing nullable
slot normalization for INT32 and opaque BYTE_ARRAY.

`ToScan.convert_rows` states that successful native IPC emission
recovers the same complete group observation through exact EOS and the
same ordered Scan table. It relates both results to the original
projection ordinals and each original footer group. The property covers
repeated positions, zero-row groups, and zero-width groups with nonzero
row counts. The oracle compares both paths on the pinned five-leaf
producer, framed empty group, and schema-only source.
[Direct agreement laws][direct-agreement-laws]

`ToScan.convert_compose_rows` connects one positional Scan projection on
the original materialized IPC table to conversion at the composed
physical ordinals. The theorem assumes valid ordinal composition, a
common checked column policy, and successful original and direct
conversions under their respective source and IPC limits. The original
Scan width is the number of original ordinals. Its typed projection
encodes the exact requested position list, including repeats and width
zero. The materialization oracle compares both paths under exact caps
on the pinned file with an empty middle group.

```sh
lake build --wfail +Silmaril.Formats.Parquet.FlatProjection.Checks
python3.13 scripts/parquet-flat-projection-oracle/check.py --out /tmp/parquet-flat-projection
```

### Logical projection with typed dictionary IPC

`FlatProjection.Events.Logical.readParquet` uses the native checked file
reader at caller-ordered leaf ordinals. It admits selected UTF-8 and
signed Int32 columns and tags their present cells as `Arrow.Value`.
`Logical.ofIpc` lifts any of the typed dictionary IPC Events adapters
into the same shared Arrow Events stream type. Logical schema labels
are the ordered field names and expanded kinds. Original Parquet
nullability, footer and page information, and IPC dictionary IDs,
updates and index validity belong to the physical observations.
A null index and a live reference to a null base value both become the
same logical null.

`Logical.project` takes an already checked `Scan.Projection` for the
emitted schema. Positions can be reordered, repeated or empty. It uses
the shared keep-all logical scan and `collect_project` relates it to
projecting after collection, including a completed prefix. Source
opening and terminal errors have disjoint IPC and Parquet tags and
retain their exact original payloads. Selected timestamps are refused at
logical schema admission. Physical Parquet narrowing has its own
terminal outcome, as described by the existing `trace_scan_prefix` law.

`collectRows` makes the shared collector's schema labels and nullable
rows directly comparable in order. `equivalent_iff_collectRows` proves
that equality of this finite view means exactly
`Arrow.Events.EventStream.Equivalent`, which also observes the terminal
status or the opening error. `replacement_parquet_project` composes
the typed IPC expansion and checked Parquet collection with the shared
projection congruence. When both readers reach EOS and agree on schema
and rows, their projected observations agree independently of dictionary
updates, record boundaries and row-group cuts.
[Adapter](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Defs.lean) ·
[Laws](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Thms.lean)

PyArrow 26.0.1 reads the pinned IPC replacement fixture with batch sizes
`[4, 2, 2, 2, 1]` and writes a Parquet companion of the expanded rows
with uncompressed V1 PLAIN pages and group sizes `[3, 3, 5]`. The native
test checks agreement including nulls at selection `[3, 1, 0, 3]`, and
checks both prefixes after an IPC retired index and a Parquet group-row
limit. The PyArrow oracle reproduces the exact companion and independently
verifies its schema, ordered cells and group cuts.
[Fixture oracle](../../../scripts/arrow-ipc-dictionary/parquet_logical_events.py)

#### Nullable Int32 filter before projection

`Logical.scanInt32` uses the existing
`Snapshot.FlatInt32.Pruning.Query.predicate` on the full logical row with
one nullable signed Int32 comparison. The query ordinal refers to the
opened logical schema, including its caller-ordered Parquet fields.
Null, non-Int32 and missing cells yield unknown. Shared `Scan.select`
keeps true rows in order, and the output projection may omit the
predicate column.

`collect_scanInt32` proves the same ordered rows as filtering and then
projecting the collected prefix, with the source outcome intact.
`scanInt32_equivalent` and `replacement_parquet_scanInt32` apply the
existing shared Events equivalence to this query across the two readers.
The pinned native pair and the PyArrow oracle compare `amount > 0` with
output positions `[3, 0, 3]`. The native case also checks a retired IPC
index and a Parquet group-row limit after distinct completed prefixes.

The checked row-group pruning theorem applies to the all-Int32
snapshot reader with its original decoder and admitted bounds. Hive
file skipping has separate partition rejection and EOF premises. The
mixed logical query works on completed decoder events and carries the
original opening or read outcome.
[Query and laws](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Int32/Thms.lean) ·
[Checked pruning](parquet-flat-arrow.md#checked-source-validation)

#### Checked mixed Int32 row-group pruning

`Logical.Int32Pruning.validate` opens the same bounded UTF-8/Int32
reader. The caller selects the predicate by logical position, and the
binding identifies the corresponding physical footer leaf. For each
group with usable modern signed Int32 bounds it decodes every selected
column with the original decoder and checks that the interval contains
every live predicate value. The private certificate fixes those bytes,
the ordered leaf selection, the predicate position and all reader
limits. Admission releases the decoded batches and keeps the bounds.

`Checked.scan` reuses the certificate for a signed comparison and a
logical projection. It visits the retained groups in original footer
order and applies the same full-row predicate before selecting columns.
Missing or ineligible bounds retain the group. Each omitted group has
a successful decode under the exact reader limits and an excluding
interval that contributes no true row, including when its predicate
cell is null. `Checked.scan_equivalent` gives the original output
schema, row order and terminal outcome after successful admission.
The reader can still refuse a retained group at its original ordinal.
Admission failures have their own result. This guarantee uses
successful decoding of omitted groups and allows failures in retained
groups. Skips reduce group decoding on subsequent scans, after
admission has paid for the bounds-candidate reads.

The pinned Parquet companion exercises two query-time group reads
after three admission reads for `amount < 0`, with a reordered logical
predicate ordinal and with the amount omitted from the output. The
native controls use labeled mutations for an inexact bound, a false
interval and a corrupt selected UTF-8 page in an otherwise excludable
group. The inexact bound retains a late group's row-limit error and
the filtered prefix. PyArrow independently checks the pinned group
bounds, negative comparison and mutation behavior.
[Admission and scan](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Int32/Pruning/Defs.lean) ·
[Equivalence law](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Int32/Pruning/Thms.lean)

[laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/Thms.lean
[oracle]: ../../../scripts/parquet-flat-projection-oracle/check.py
[composition-laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/Composition/Thms.lean
[composition-oracle]: ../../../scripts/parquet-flat-projection-composition-oracle/check.py
[success-oracle]: ../../../scripts/parquet-flat-projection-success-oracle/check.py
[ipc-event-laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/Composition/Ipc/Thms.lean
[ipc-event-oracle]: ../../../scripts/parquet-flat-projection-ipc-events-oracle/check.py
[algebra-laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/Composition/Ipc/Algebra/Thms.lean
[algebra-oracle]: ../../../scripts/parquet-flat-ipc-observation-algebra-oracle/check.py
[relational-rows-laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/Composition/Ipc/Rows/Thms.lean
[relational-rows-oracle]: ../../../scripts/parquet-flat-ipc-relational-rows-oracle/check.py
[direct-agreement-laws]: ../../../Silmaril/Formats/Parquet/FlatProjection/ToScan/Thms.lean
