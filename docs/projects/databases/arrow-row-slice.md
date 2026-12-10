# Ordered Arrow row slicing

[RowSlice.Defs](../../../Silmaril/Formats/Arrow/RowSlice/Defs.lean) takes a
zero-based natural row offset and a maximum length. The abstract operation is
`(rows.drop offset).take length`, so a window that runs beyond EOF is clipped.
Length zero or an offset at or past EOF produces no rows. Relative order,
duplicate rows, typed nullable cells, and the opened schema are preserved.

Every source batch ordinal has one output batch. Batches outside the window
become zero-row batches, and explicit zero-row batches retain their ordinals
and consume no part of the row window. Schema-only input keeps an empty batch
list. Zero-column batches retain an explicit row count for the selected rows.

[RowSlice.Thms](../../../Silmaril/Formats/Arrow/RowSlice/Thms.lean) proves exact
agreement with the abstract slice after collecting the ordered event rows. Its
ordinal law accounts for all rows in earlier batches before slicing the
selected batch. The event operation preserves open errors and terminal outcomes.
A late read or close error retains its payload, and the slice applies to the
rows already delivered even if the error follows a complete window.

## Flat IPC V5 profile

[RowSlice.Ipc.slice](../../../Silmaril/Formats/Arrow/RowSlice/Ipc.lean) uses the
bounded uncompressed little-endian Int32/Utf8 reader and checked stream writer.
It uses the same local windows to slice the decoded columns and rebuilds the
validity and Utf8 offset buffers under independent output limits. It checks
every input batch body and exact modern EOS, including when length is zero or
the requested window is filled early. A malformed suffix refuses the entire
conversion. Names, types, nullability, field order, and batch ordinals carry
through. The adapter operates in memory on the full stream. The Lean agreement
law covers the typed event boundary, and the oracle exercises the end-to-end
wire adapter.

## Reproduction

Run the scoped build and independent oracle with
[PyArrow 26.0.1](https://pypi.org/project/pyarrow/26.0.1/).

```sh
lake build --wfail +Silmaril.Formats.Arrow.RowSlice.Examples +Silmaril.Formats.Arrow.RowSlice.Ipc
python scripts/arrow-row-slice-oracle/check.py --out /tmp/arrow-row-slice
```

The oracle compares Lean's emitted rows with `PyArrow.Table.slice` and checks
schema, per-batch row counts, and EOS. Its fixtures exercise a window across
three nonempty batches with a zero-row batch in between, duplicate rows, nulls,
empty and multibyte Utf8, exact boundaries, clipping, zero length, past-end,
schema-only and zero-column streams. Refusal controls include a corrupt Utf8
value after a complete window and separate source and output budgets. The
mixed input has SHA-256
`c6359f1c80aa31f4641860e31940eee2a8e1b1122eb2914cd8501cdbe77dc917`.
Its spanning Lean output has SHA-256
`6dea171fa28f81157a473d7b4148aee65f73527b868d575da79ef7048fab7a4b`.
