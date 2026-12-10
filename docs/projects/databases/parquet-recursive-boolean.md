# Checked BOOLEAN leaves for recursive Parquet

`Parquet.RecursiveSchema.Boolean.openFile` binds one physical column by
its original footer ordinal. It uses the existing checked schema walk
and original Compact items to check the selected BOOLEAN declaration
and its canonical Struct and LIST ancestors. The plan retains
nullable sites, repeated-wrapper thresholds, the exact physical
path and the original SchemaElement ordinal. Other columns can have
signed physical types.

`Boolean.Chunk.bind` binds that plan to an original chunk in a
specified row group. `Boolean.Chunk.read` returns ordered original
pages with absolute section spans, repetition and definition levels,
and `Option Bool` values indexed by slot. A present false is
`some false`. An absent value consumes zero packed bits. Its original
definition level identifies whether a leaf, Struct or LIST was
absent or a LIST was empty.

## Page contract

The admitted column profile is unindexed UNCOMPRESSED PLAIN Data
Page V1 or V2 with no dictionary. The reader shares the signed
ListPath ancestry scan and exact level-section witnesses. It uses
the existing PLAIN Boolean decoder for the exact
`ceil(presentSlots / 8)` LSB-first bytes. V1 continues its live
ancestor state across pages. V2 validates the raw level lengths,
each page's row and null counts and complete-row boundary. A
zero-width level section consumes no bytes.

The carrier and read certificate bind the original group and
column, metadata path and type, the page chain, stored CRC,
header-inclusive byte totals, and final slot and row counts.
The per-page witness ties each packed bit to the original
payload slice and the original definition mask. Source refusals
retain typed causes and original column and page positions for
the reached chunk or payload check.

## Tree integration

This slice exposes the checked path and typed physical slots as a
foundation. The next slice is one shared mixed-leaf Tree reader
that dispatches each checked leaf at its original type, joins
shared occurrences using the same repetition and definition axes,
and proves exact Boolean and signed leaf reprojection. The current
signed Tree APIs, the recursive Arrow IPC declaration and existing
writers keep their current admission. Arrow's bitmap machinery is
available for a later typed Boolean IPC adapter.

## Verification

The independently inspected pinned PyArrow samples exercise
zero-repetition and repeated Boolean paths, required and nullable
leaves beside INT32 and INT64, null Structs and null and empty
LISTs, and present false and null values. They provide genuine
PLAIN V1 and PLAIN V2 pages, including pages with more than eight
physical Boolean values. The oracle checks original byte spans,
CRC, level counts, and every signed or Boolean column's position
in the declaration. It compares the checked Boolean page values
and cursor states with independent wire inspection. Typed
controls cover bounds, original late CRC and packed extent errors,
unsupported RLE and compression, and signed profile admission.
[Fixture pins](../../../scripts/parquet-recursive-boolean-oracle/fixtures.json)

~~~sh
lake build --wfail +Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Schema.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-boolean-oracle/Axioms.lean
python3 scripts/parquet-recursive-boolean-oracle/check.py
~~~
