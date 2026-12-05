# Fixed flat PLAIN Parquet whole-file relation

`Silmaril.Formats.Parquet.WholeFile.valid` is a fixed profile for a flat file
with exactly two selected leaves. The INT32 leaf must occupy physical schema
position 0 and the BYTE_ARRAY leaf position 1. Both use the existing codec-0
PLAIN admission. The relation is separate from unrestricted Parquet validity.

`openFileOrdered` rejects a swapped selection. `Derivation.ordered` and
`Derivation.orderedBindings` retain the order premise in every whole-file
witness. `Derivation.readAll` records complete ordered group decoding, while
`Derivation.groupWire` retains page, chunk, and physical slot evidence outside
the abstract table observation. `derivation_of_complete_read` derives the
row-group count from `List.Forall₂.length_eq`, derives each group witness from
`List.Forall₂.get` and `readGroup_wire`, and packages a checked ordered open,
complete reader result, and per-group wire witnesses into a
`WholeFile.Derivation`. `valid_of_complete_read` returns the declarative
`valid` judgment directly from those admissions and the complete reader.

The executable controls are in
[`WholeFile.Tests`](../../Silmaril/Formats/Parquet/WholeFile/Tests.lean).
They check every row in both positive groups, including null and empty-byte
cells, reject a genuinely reversed physical schema with correctly typed
selectors, and retain a malformed referenced payload chunk as an exact read
failure.
Independent PyArrow 26.0.1 and Thrift 0.25.0 checks are in
[`scripts/parquet-int32-byte-array-group/Check.py`](../../scripts/parquet-int32-byte-array-group/Check.py).
They compare exact ordered tables, page counts, and the malformed referenced
chunk. The malformed control is intentionally selected, so the relation does
not claim to erase a reachable physical error.

An independently generated reversed-schema control can be produced with the
pinned PyArrow producer using
[`GenerateReversed.py`](../../scripts/parquet-int32-byte-array-group/GenerateReversed.py).
The checked-in control is checked byte-for-byte and by SHA-256
with [`CheckReversed.py`](../../scripts/parquet-int32-byte-array-group/CheckReversed.py).
The normative clause inventory for extending this profile is tracked in
[`parquet-normative-coverage-inventory.md`](parquet-normative-coverage-inventory.md).

Scoped build:

```sh
lake build --wfail \
  +Silmaril.Formats.Parquet.WholeFile.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Tests
```
