# Fixed flat PLAIN Parquet whole-file relation

`Silmaril.Formats.Parquet.WholeFile.valid` is a fixed profile for a flat file
with exactly two selected leaves. The INT32 leaf must occupy physical schema
position 0 and the BYTE_ARRAY leaf position 1. Both use the existing codec-0
PLAIN admission. The relation is separate from unrestricted Parquet validity.

`openFileOrdered` rejects a swapped selection. `Derivation.ordered` and
`Derivation.orderedBindings` retain the order premise in every whole-file
witness. `Derivation.readAll` records complete ordered group decoding, while
`Derivation.groupWire` retains page, chunk, and physical slot evidence outside
the abstract table observation. `derivation_of_complete_read` packages a
checked ordered open, complete reader result, row-group count, and per-group
wire witnesses into a `WholeFile.Derivation`.

The executable controls are in
[`WholeFile.Tests`](../../Silmaril/Formats/Parquet/WholeFile/Tests.lean).
They check a pinned PyArrow-produced positive file, reject swapped physical
order, and retain a malformed referenced payload chunk as a read failure.
Independent PyArrow 26.0.1 and Thrift 0.25.0 checks are in
[`scripts/parquet-int32-byte-array-group/Check.py`](../../scripts/parquet-int32-byte-array-group/Check.py).
They compare exact ordered tables, page counts, and the malformed referenced
chunk. The malformed control is intentionally selected, so the relation does
not claim to erase a reachable physical error.

Scoped build:

```sh
lake build --wfail \
  +Silmaril.Formats.Parquet.WholeFile.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Tests
```
