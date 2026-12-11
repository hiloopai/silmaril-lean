# Checked recursive Parquet BYTE_ARRAY leaf

`Silmaril.Formats.Parquet.RecursiveSchema.ByteArray` reads one opaque
BYTE_ARRAY leaf selected by physical column ordinal. `openFile` checks the
original footer, including the complete positional path and its canonical
LIST and Struct ancestors. The primitive declaration must be unannotated.
`bind` associates the selected leaf with the original column chunk in a
row group and checks the physical type, path, encoding declarations and
chunk extent. The admitted chunks are unindexed, UNCOMPRESSED and PLAIN,
with Data Page V1 or V2. The Tree dispatcher still uses its existing leaf
profiles.

Boolean and BYTE_ARRAY use the same path binder, bounded frame traversal,
level scanner, CRC checks, row and slot accounting, and original span and
total certificates. V1 retains its continuation state across page cuts.
V2 keeps raw level spans, requires complete rows and checks the declared
null count. Zero-width level handling comes from the repeated scanner.
The BYTE_ARRAY specialization uses the existing PLAIN decoder. It consumes
one four-byte little-endian length and its opaque octets for each fully
defined slot. A defined value of length zero keeps its four-byte prefix
and produces `some Bytes.empty`.

Chunk, row, slot, page-body and level limits apply before their respective
traversals or allocations. The PLAIN decoder checks the encoded value
section length before decoding it and checks each declared length against
the per-value limit and remaining extent before extracting its bytes.

`read_wire` certifies the original checked frames and their state chain.
`Wire.payload` relates the original value span to the exact ordered byte
sequence and definition mask. `PayloadWire.value_at` locates a defined
value's original four-byte prefix and original byte slice, counting earlier
defined values in order. Logical annotations, compression, dictionaries
and other encodings retain typed refusals. This leaf reader does not
interpret text or provide row reconstruction, a writer or an Arrow bridge.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-byte-array-oracle/Axioms.lean
python3 scripts/parquet-recursive-byte-array-oracle/check.py
~~~

The pinned PyArrow fixtures have required and optional binary values under
a nullable Struct and LIST, as well as a nested leaf with repetition depth
zero. Two row groups per page version contain null records, null and empty
lists, absent elements, empty binary and opaque non-UTF-8 octets. The
oracle independently inspects the Compact headers, CRCs, level streams,
length words and original page intervals. A labeled CRC control and a
labeled shortened value retain the reached group, column, page and cursor
in their typed refusals.
[Fixture pins](../../../scripts/parquet-recursive-byte-array-oracle/fixtures.json)
