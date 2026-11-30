# Checked indexed Arrow IPC files with multiple dictionary deltas

`Dictionary.File.Many.Delta.readIndex` opens a bounded, uncompressed V5
file with distinct flat Utf8 dictionary fields and signed Int32 indices.
Each declared ID must receive one full base. A delta requires its own
base earlier in the dictionary footer vector. A second full block for
an active ID is refused as a replacement.

The reader validates descriptor alignment, extents, non-overlap, matching
schemas and EOS in the same physical layout as the strict file reader.
It folds dictionary updates in dictionary footer order, appending to
the named ID. Every record addresses the final dictionaries, including
records physically before their bases or deltas. Observations retain
record footer order. [Pinned Arrow IPC file specification](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#ipc-file-format)

Opening checks all dictionary and record headers before decoding any
dictionary body. Padded dictionary bytes, active entries, decoded entries,
delta count and record rows have shared caps. Dictionary copy work sums
the updated ID's resulting size at each dictionary block, including
full bases. The overall work cap also charges schema and layout work,
frame validation, binding and record decoding. Update refusals carry
the dictionary footer ordinal and frame offset. Selected record failures
retain the record offset and identify the schema ID and row for an
invalid index.

Lean proves that each dictionary update and selected record comes from
its original descriptor and typed wire bytes. An ID's final lookup
depends only on its own footer subsequence. Indexed reads agree with
sequential observation through the first failed record, which retains
its footer ordinal and offset. [Public theorems](../../Silmaril/Formats/Arrow/Dictionary/File/Many/Delta/Thms.lean)

## Interoperability

PyArrow 26.0.1 independently produces and reads
`file-many-dictionary-deltas.arrow` with three nonnegative IDs, three
appends across two IDs and four record batches with nullable indices.
`file-many-dictionary-deltas-reordered.arrow` is a labeled mutation.
It relocates intact frames and rewrites both footer vectors. It places
a record and a delta physically before their corresponding base and
swaps two same-ID deltas in the dictionary footer. PyArrow and Lean
observe the resulting change in that ID's final index mapping. The
other IDs' dictionaries are identical across the two fixtures.

Run the pinned producer and replay from the repository root.

```sh
python scripts/arrow-ipc-dictionary/fixtures.py
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
```
