# Flat Arrow IPC row filter

[RowFilter.Defs](../../../Silmaril/Formats/Arrow/RowFilter/Defs.lean) applies a
predicate to ordered Arrow batch events with nullable signed Int32 and Utf8
cells. A comparison takes a finite column ordinal with a proof of its declared
type. Int32 uses signed strict less-than. Utf8 uses exact string equality,
including the empty string. Both yield unknown on null. A null test yields a
definite Boolean, and a constant can supply true, false or unknown. The filter
keeps only true rows and preserves their order and multiplicity.

[RowFilter.Thms](../../../Silmaril/Formats/Arrow/RowFilter/Thms.lean) proves that
collecting the filtered events gives exactly `Scan.select` on the original
ordered table, with the original schema and terminal outcome. The batch law
identifies the filtered rows at each original ordinal, including input batches
that are empty or become empty. Open errors and terminal error payloads pass
through the event operation. The positional projection law from
[#5641](https://github.com/hiloopai/silmaril-lean/pull/5641) gives the exact
downstream projected batch at the same ordinal, even at width zero.

## IPC profile

[RowFilter.Ipc.filter](../../../Silmaril/Formats/Arrow/RowFilter/Ipc.lean) is a
pure in-memory IPC stream conversion. It fully validates the bounded,
uncompressed little-endian V5 flat Int32/Utf8 input through exact modern EOS,
then binds the predicate against the decoded field list and filters its typed
rows. Names, types, nullability, field order and batch ordinals carry through.
Schema-only streams stay schema-only. Constant predicates also work on
zero-column batches, whose row counts are explicit.

The existing [flat stream writer](arrow-ipc-stream.md) builds fresh validity
bitmaps and signed Utf8 offsets using the selected cells and emits exact EOS.
Its output budgets are checked independently from the input budgets. A read,
predicate binding or write error returns an error for the entire IPC
conversion. The event theorems cover typed decoded rows and terminal outcomes.
The existing writer laws apply to its admitted batch inputs, and the fixture
comparison exercises the complete IPC conversion. Slice, additional Arrow
layouts, Parquet statistics and Hive composition remain separate profiles.

## Reproduction

Build the scoped proof root and run the independent oracle with
[PyArrow 26.0.1](https://pypi.org/project/pyarrow/26.0.1/).

```sh
lake build --wfail +Silmaril.Formats.Arrow.RowFilter.Examples +Silmaril.Formats.Arrow.RowFilter.Ipc
python scripts/arrow-row-filter-oracle/check.py --out /tmp/arrow-row-filter
```

The oracle writes PyArrow input streams and reads Lean's actual output. It
compares each batch against PyArrow compute with null masks dropped. Controls
cover duplicate field names and rows, signed endpoints, null and empty text,
multibyte text, a required payload, batches with no survivors, schema-only and
zero-column streams, wrong column bindings, both row budgets and malformed or
unsupported input. The mixed input has SHA-256
`f447d802484a4e8b32403d8e8b57a32eed3c4a384c3dc45a95fe904eec40605b`.
Its Lean signed-filter output has SHA-256
`821da0c8c8bb4805a3f3b8297e3b3da422779d20961fbf5e2abbc74fdc18ea11`.
