# Validated Parquet Int32 page-window pruning

`ColumnIndex.Signed.Pruning.prepare` takes an existing flat Int32 binding on
an immutable checked snapshot and one original row-group ordinal. It uses the
signed ColumnIndex profile for unannotated physical Int32 with TYPE_ORDER,
and the existing CRC-free uncompressed PLAIN V1/V2 reader. The flat leaf can be
required or optional. The binding and reader limits index the certificate,
so a query cannot substitute another source, selected leaf or page budget.

[Preparation and query API](../../../Silmaril/Formats/Parquet/ColumnIndex/Signed/Pruning/Defs.lean) ·
[Signed profile](parquet-column-index-signed.md) ·
[OffsetIndex](parquet-offset-index.md)

Preparation pays for a successful full decode of the selected column in the
group. It validates both indexes against the original frames and half-open
group-relative page windows, then checks the signed bounds and null claims
against those decoded slots. The private certificate keeps original frame
and index metadata and checked bounds. Decoded rows are released. An absent
index refuses preparation. Invalid metadata or a false bound returns the
signed diagnostic. A failed original data read retains its error, including
the original page ordinal and offset, before any index-based omission is
possible. The ordinary full-column query is available independently.

`Checked.retainedPages` reports the original ordinals and full page windows
that the query will visit. The shared signed equality or strict comparison
omits a window when its checked interval excludes every match or its
verified slots are all null. Retained windows use the original byte slices
with the same scalar callback. The shared `Logical.scanInt32` sees the
selected field at logical position zero, keeps true rows only, and applies
the caller's ordered projection afterward. Query-time savings are repeat
page-body decodes within the already captured bytes. Preparation has
already read the entire selected column.

`verified_of_checks` relates the exact page frames, slots and bounds
to the successful original decoder and both checked indexes.
`Checked.scan_equivalent` proves that the prepared scan and the ordinary full
selected-column scan agree on ordered projected rows, schema and EOS.
The theorem uses admission of every original page. The two reads may have
different batch boundaries. It makes no claim about pruning a failed
source read.

This slice selects one column in one group. The mixed row-window assembly
bridge uses these retained intervals with independently cut output columns
after a successful complete group read. Its scope and remaining
selective-decode obligations are in the [mixed profile](parquet-mixed-row-window.md).

[Page correspondence law](../../../Silmaril/Formats/Parquet/ColumnIndex/Signed/Thms.lean) ·
[Query equivalence](../../../Silmaril/Formats/Parquet/ColumnIndex/Signed/Pruning/Thms.lean)

## Reproduction

Use [PyArrow 26.0.1 and Thrift 0.25.0](../../../tests/formats/columnar-timestamp-wire/requirements.txt).

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Axioms
.lake/build/bin/arrow_ipc_metadata_tests
lake env leanchecker --fresh Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Thms
python3 -I scripts/parquet-column-index-signed/Pruning.py
```

The native controls reuse the pinned V1 and V2 three-page groups. For
`number > 10`, admission permits omitting an excluding page and an all-null
page and keeps window `[8,12)`. For `number > 2`, the two retained windows
contribute `[3, 7, 2147483647]` in order. The checks also cover dropping
the predicate column, absent indexes, a well-shaped false bound, reader
and index limits, and a late data failure. The PyArrow/Thrift oracle
independently checks the original windows, PyArrow's filtered rows and the
absent and false index controls. Existing fixture bytes are reused.

[Native controls](../../../Silmaril/Formats/Parquet/ColumnIndex/Signed/Pruning/Tests.lean) ·
[Independent oracle](../../../scripts/parquet-column-index-signed/Pruning.py)
