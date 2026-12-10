# Checked mixed Parquet row-window assembly

`FlatProjection.Events.RowWindow.readRetained` takes a signed Int32 page
certificate and a checked flat Events projection on the same immutable
snapshot and original row-group ordinal. The existing certificate selects
the group-relative, half-open intervals for one signed equality or strict
comparison. `readWindows` also accepts caller-ordered windows directly.
It preserves request order and multiplicity and requires every endpoint
to lie inside the group.

The assembler covers selected required or optional physical Int32 and
annotated UTF-8 columns using the existing CRC-free, uncompressed PLAIN
DataPage V1/V2 Events reader. It first completes that reader's selected
group, including UTF-8 validation, then reframes each selected chunk with
the same framing limits. It checks that the original page slot counts cover
the completed group. Each window is clipped independently at each column's
own cuts, and the clips are concatenated in page order. The output is one
typed Events batch per window and preserves the selected schema and nulls.
The query still evaluates the shared nullable predicate before ordered
projection. A null predicate yields unknown and drops the row.

The reader applies its existing field, row, byte, page and value limits.
The window cap defaults to 1,024. The assembly cap defaults to 1,048,576 work
units, calculated as the window count multiplied by one plus the sum of
selected page counts plus the group row count times the selected width.
This charges repetitions and all selected columns before assembly.
Original reader errors retain the group, selected position, column and
decoder payload after the field and window count caps pass. Out-of-group
requests and extra assembly limits have their own refusals.

`assemble_exact` equates the concatenated clips to the shared row slice.
`readWindows_exact` identifies the exact typed reference batches from the
successful full group read. `readRetained_rows_exact` gives the same ordered
rows as applying the retained intervals to the unpruned group collection.
`readWindows_sourceError` preserves the source payload. The executable
query test compares the retained-window query to the full-group query for
the pinned fixture. The Lean statement covers window assembly. Extending
it to omit output page decoding uses the separate prepared per-column
reader and its exact slice law. The mixed assembler here decodes all
selected bodies and then reads their headers again.
[Selective column prerequisite](parquet-selective-column-window.md)

[Assembly API](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Defs.lean) ·
[Lean laws](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Thms.lean) ·
[Predicate page admission](parquet-column-index-pruning.md)

## Reproduction

The 1,796-byte [PyArrow fixture](../../../data/parquet-mixed-row-window/mixed-v1.parquet)
has SHA-256 `031cabfa5fb776190b3dd1737d3cc58746748a5b290a1992befa45f5b721ee1b`.
The oracle uses [PyArrow 26.0.1 and Thrift 0.25.0](../../../tests/formats/columnar-timestamp-wire/requirements.txt)
to regenerate the exact bytes, check both OffsetIndexes against the page
headers, and read the rows. Int32 cuts are `[0,4,8,12]` and UTF-8 cuts are
`[0,2,6,8,12]`. The predicate `number > 0` retains `[4,8)`, which starts
inside the UTF-8 page `[2,6)` and then crosses into `[6,8)`. Both the native
test and the oracle compare the retained rows and the filter/project
result after dropping the predicate field. The native test also checks an
out-of-group endpoint, an original UTF-8 reader refusal, and the exact and
one-under assembly caps. [Independent oracle](../../../scripts/parquet-mixed-row-window/Oracle.py) ·
[Native controls](../../../Silmaril/Formats/Parquet/FlatProjection/Events/RowWindow/Tests.lean)

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Axioms
.lake/build/bin/arrow_ipc_metadata_tests
lake env leanchecker --fresh Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Thms
python3 -I scripts/parquet-mixed-row-window/Oracle.py
```
