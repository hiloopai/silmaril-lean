# Prepared mixed Parquet page query

`FlatProjection.Events.RowWindow.Query.prepare` admits one original row
group and two caller-selected flat leaves of a checked Parquet file. The
logical input order is the signed Int32 predicate field followed by the
annotated UTF-8 field. Either leaf may be required or optional. Both use the
existing CRC-free uncompressed PLAIN DataPage V1/V2 reader. The predicate
leaf must also pass the signed page-index profile, including the absence
of a logical or converted annotation and the original TYPE_ORDER claim.

Preparation uses the existing native mixed binder and completes the
ordinary two-column group read, including strict UTF-8 checks. An original
read failure is returned with its group, field, physical column and
decoder payload. The signed certificate then checks the predicate's
ColumnIndex and OffsetIndex against the decoded values and original frames.
The two selective column plans establish their independent frame-derived
row partitions from that same immutable snapshot, group and reader limits.
Preparation decodes the Int32 column for the mixed read, signed admission
and its own plan. It decodes the UTF-8 column for the mixed read and its
physical plan. The decoded admission slots are released.

`Prepared.run` uses the signed decision for one existing equal-to,
less-than or greater-than comparison. Its retained half-open intervals
use group-relative absolute row positions. Each column decodes the bodies
intersecting those intervals, applies its own clips and returns the
original successful callback ordinals. Assembly decodes the resulting
UTF-8 slots, then supplies both aligned columns to the shared nullable
Int32 Events scan. Unknown predicates drop their rows, and the caller's
ordered projection can omit the predicate, repeat fields, or select no
columns.

The request window cap and all selected body charges are cumulative
across both columns. Before either body decoder runs, the query charges
the signed decision's page traversal, both sets of planning visits twice
(preflight and execution), and each scheduled body's declared slots and
physical and decoded bytes. It also charges
`rows * (rows + 1) * (2 + projectedWidth)` conservatively for the
shared list-based row assembly and projection. The existing reader
field cap bounds projected width. Repeat-query savings are body decodes
on captured bytes. Preparation pays for full reads and validated geometry.

`Checked.filter_retained` proves that signed omission preserves the
matching rows of any ordered payload aligned to the certified Int32
slots. `Prepared.run_equivalent` combines that law with exact per-column
slices, strict UTF-8 selection and the shared Events collector. After
admission and query-budget success it gives equality of the ordered
projected rows, schema and EOS with `Prepared.reference`, which reads the
same checked group in full. Each unsupported condition refuses the
relevant admission step. The single-group API remains available alongside
the ordered file API below.

[API](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Defs.lean) ·
[Query law](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Thms.lean) ·
[Signed omission](parquet-column-index-pruning.md) ·
[Independent per-column windows](parquet-selective-column-window.md)

## Ordered footer groups

`Query.Groups.prepare` opens and binds the pair once, then prepares
every original row group in footer order. It shares the immutable input,
the original physical leaf ordinals and the exact reader and index limits
across that sequence. The same signed certificate, uncompressed PLAIN
V1/V2 profile and independent per-column row cuts apply to each group.
Admission failures identify the original group and retain the underlying
single-group cause. Preparation requires successful complete selected
reads, including UTF-8 validation on pages that a later query may omit.

The default preparation allowance is 268,435,456 units. It charges the
input byte extent at open, then checks the sum of the selected group
charges before decoding any selected bodies. Each group charges one
dispatch unit, five times its row count for the three predicate and two
text full decodes, five predicate-chunk spans and three text-chunk spans
for the framing passes, the footer extent for the signed order check,
and the predicate ColumnIndex and OffsetIndex extents. Extents come from
checked bounds on the original file. The file length supplies a
conservative charge for an unusable referenced extent and the original
reader still checks validity. This is a volume allowance. The individual
reader caps still govern header lookahead, page traversal and decoding.

`Groups.Prepared.run` first charges one plus projected width for the
result schema and a dispatch unit per original group. It debits the
remaining window and work quotas using the single-group planner, with
work for both columns, before any repeat-query body calls. A window
counts once as a group-relative row interval. Both columns' page visits
and callback charges count toward work. A rejected plan reports the
original group and the local cause under the remaining allowance.
Successful visits include the original footer ordinal, retained
group-relative intervals and actual decoder callback ordinals in each
column. A group with no retained intervals has an empty visit.
Preparation reads and validates the immutable input. Repeat queries
save decoder calls on captured bytes.

`prepare_snapshot` fixes the original input and selected ordinals,
`Prepared.full_trace` witnesses the unpruned file's EOS, and
`Prepared.run_equivalent` equates the common logical result with the
ordinary ordered full-file query. The result preserves the shared
nullable predicate, ordered projection and EOS, with cumulative caps
and the original group ordinals. Retained windows may induce a different
logical batch partition.
[Ordered file API](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Groups/Defs.lean) ·
[Proofs](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Groups/Thms.lean)

## Reproduction

The native regression reuses the [pinned PyArrow file](../../../data/parquet-mixed-row-window/mixed-v1.parquet).
For `number > 0`, it checks the retained interval `[4,8)` and actual
callback ordinals `[1]` for Int32 and `[1,2]` for UTF-8. The predicate
column is omitted from output. The resulting text rows are a null and
two non-null strings in order. The null predicate row is discarded.
The checks cover EOS for an empty answer with zero body decodes, the exact
508-unit budget and a one-unit short budget, and a corrupt UTF-8 value in
an omitted page. PyArrow 26.0.1 and Thrift 0.25.0 independently regenerate
the original bytes, check both sets of page cuts, compare filtered rows,
and reject the same localized corruption.

```sh
lake build --wfail parquet-flat-scan-regression +Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Axioms
.lake/build/bin/parquet-flat-scan-regression
lake env leanchecker --fresh Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Thms
python3 -I scripts/parquet-mixed-row-window/Oracle.py
```

[Native regression](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Tests.lean) ·
[Independent oracle](../../../scripts/parquet-mixed-row-window/Oracle.py)

The ordered-group regression uses a separate [three-group PyArrow pin](../../../data/parquet-mixed-selective-groups/mixed-v1.parquet).
The predicate `number > 0` retains `[4,8)` in groups 0 and 2 and has no
retained intervals in group 1. Each retained interval invokes predicate
page 1 and UTF-8 pages 1 and 2. The six ordered text rows include two
nulls, and the projection omits the predicate column. The native checks
exercise the exact 14,743-unit preparation cap, the 1,024-unit repeat cap
and two-window cap, their one-under refusals, and a corrupt UTF-8 value
in the excluded middle group. PyArrow 26.0.1 and Thrift 0.25.0 regenerate
the input, inspect unequal cuts and extents in all groups, compare the
nullable projected rows, and independently refuse the same corruption.

```sh
roots='parquet-flat-scan-regression +Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Thms
python3 -I scripts/parquet-mixed-selective-groups/Oracle.py
```

[Ordered-group regression](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Groups/Tests.lean) ·
[PyArrow and Thrift oracle](../../../scripts/parquet-mixed-selective-groups/Oracle.py)

## Ordered selected leaves

The opt-in `Query.Leaves` profile opens one immutable V1 uncompressed snapshot with the signed nullable Int32 predicate at position zero and additional distinct nullable UTF-8 or Int32 leaves. It rejects repeated physical ordinals, non-predicate first leaves, unsupported kinds, and any full-read or index error before repeat-query callbacks. Predicate-retained windows are shared across every selected leaf, and the query charges all leaf windows and work across all footer groups under one budget. `scripts/parquet-mixed-selective-leaves/Oracle.py` pins PyArrow 26.0.1 and Thrift 0.25.0, checks independent cuts `[[0,4,8,12],[0,2,6,8,12],[0,4,6,10,12]]`, permuted nullable projection, original spans, and invalid UTF-8 refusal in an excluded group.

`Query.Leaves.scan_batches_equivalent` is the public logical bridge. It compares a successful executor readback with the ordinary full scan on the same checked snapshot, with explicit EOS and the same nullable predicate and ordered projection. `leaf_int32_read_exact` and `leaf_utf8_read_exact` derive each actual executor leaf's selected slots and original callback ordinals from `Selective.Prepared.read_exact` plus the checked full-column admission. `group_readWindow_rowCount` proves row-count alignment directly from the successful group executor. `LeafReadback` packages the remaining exact value-level per-window obligation for the existing group assembly seam. `run_equivalent_of_rows` records the remaining dependent group-fold witness supplied to the logical bridge. The selective reader is not used as the reference scan.
