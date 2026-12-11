# Bounded positional Arrow row take

`RowTake.take` accepts the checked uncompressed, little-endian flat Int32/Utf8
IPC V5 stream profile. It reads the complete source through exact modern EOS
and addresses the resulting ordered table by zero-based natural ordinals.
The ordinals may cross input batch boundaries, repeat a row or reverse its
position. Empty batches contribute zero to the ordinal count. An empty
request emits one zero-row batch. A zero-column schema retains the count of
selected rows.

The table's existing positional primitive is optional list lookup
(`rows[ordinal]?`). The take uses that lookup on a dense array of all decoded
rows. A missing ordinal refuses the whole request with
`rowOutOfRange ordinal rowCount` for the first missing ordinal in request
order. Input framing and body validation run before lookup, so malformed
input still refuses an empty or already satisfiable request. Successful
output has the same ordered names, kinds and nullability, and encodes the
selected nullable cells in one canonical RecordBatch.

[Take API](../../../Silmaril/Formats/Arrow/RowTake/Defs.lean) ·
[Shared flat row packing](../../../Silmaril/Formats/Arrow/Writer/Rows/Defs.lean) ·
[Existing row slice](arrow-row-slice.md)

The input byte and request count caps run before decoding. The input reader
checks its own per-frame and aggregate row and cell limits. The output
batch, field, row and cell limits run before gathering, including the count
of repeated ordinals. Packing and writing reuse the flat writer's signed
offset checks, padded body cap and per-message metadata cap. The body
size includes every repeated text occurrence. The writer measures the body
and metadata frames before materializing their corresponding bytes. Assembly
has two metadata frames, one body and EOS.
The adapter materializes the input in memory before selection.

`select_eq_list` proves equality with the ordered traversal of checked
table lookups. `getElem?_flatten_batch` gives the global index of a valid row
by adding the sizes of preceding batches. `take_readback` connects every
successful emission to exact public-reader recovery of the declared schema
and these selected rows through EOS. Input, request, and writer refusals
have separate outcomes.

[Theorems](../../../Silmaril/Formats/Arrow/RowTake/Thms.lean)

## Reproduction

Use the existing [hash-pinned PyArrow 26.0.1 environment](../../../tests/formats/arrow-ipc/requirements.txt).

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.RowTake.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.RowTake.Thms
out=$(mktemp -d)
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures "$out"
python3 -I scripts/arrow-row-take-oracle/check.py "$out"
```

Native controls reuse the pinned Int32/Utf8 input with batch counts
`[4, 0, 1, 1]`. They cover reordered and repeated ordinals, nullable cells,
empty and zero-column output, out-of-range refusal, a missing EOS, and exact
and one-under limits. The PyArrow oracle compares actual Lean output against
`Table.take` on the same pinned source for the repeated request and for the
empty request, and verifies the schema, result batch count, output hashes and EOS.

[Native controls](../../../Silmaril/Formats/Arrow/RowTake/Tests.lean) ·
[Independent oracle](../../../scripts/arrow-row-take-oracle/check.py)
