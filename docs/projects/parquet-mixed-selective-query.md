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
relevant admission step. The API covers the selected pair in one group.

[API](../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Defs.lean) ·
[Query law](../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Thms.lean) ·
[Signed omission](parquet-column-index-pruning.md) ·
[Independent per-column windows](parquet-selective-column-window.md)

## Reproduction

The native regression reuses the [pinned PyArrow file](../../data/parquet-mixed-row-window/mixed-v1.parquet).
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

[Native regression](../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Query/Tests.lean) ·
[Independent oracle](../../scripts/parquet-mixed-row-window/Oracle.py)
