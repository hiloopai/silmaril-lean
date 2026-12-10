# Ordered SQLite table projection through Parquet

`Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection` projects two
columns from a checked [SQLite relational table][checked] and feeds the
[materialized Int32 and UTF-8 TEXT Parquet adapter][parquet]. Use `resolve`
with the table schema's normalized column names, in integer and text role
order. Set `textFirst` to choose the output order. Resolution refuses a missing
name or two names that select the same column.

`observe` reads the selected cells in `CheckedTable.rows` order. Its exact
observation is a list map over those rows, preserving duplicate projections
and each SQLite storage value. The output descriptor uses the schema's
column names and propagates required flags from declared `NOT NULL`, enforced
STRICT or WITHOUT ROWID primary keys, and an INTEGER PRIMARY KEY rowid alias.
The proof shows every required flag holds for each checked row. The projection
operates on the supplied logical snapshot. The ordering contract is that
snapshot's list order, and the only output file format is Parquet.

`encode` checks the row cap before projection and applies the landed writer's
limits and admission rules. Selected present values must be INTEGER in the
signed Int32 range or well-formed UTF-8 TEXT, as specified by their roles.
No affinity conversion is applied. The writer refuses incompatible storage
classes, narrowing, unsupported TEXT encodings, malformed UTF-8, invalid
field names, or exceeded limits. NULL in an optional TEXT column, present
empty TEXT, and TEXT containing multibyte characters or embedded NUL are
distinct observations. `encode_readback` proves that the emitted Parquet
decodes to the typed materialized table and the exact ordered SQLite
projection. [Theorem header][thms]

The [independent oracle][oracle] runs `SELECT payload, n FROM fixture ORDER BY
seq` in CPython 3.13.5 with SQLite 3.46.1 and checks the query fields, schema
nullability, storage classes, duplicates and full UTF-8 bytes via
`CAST(payload AS BLOB)`. The canonical query observation has SHA-256
`c5003f298c0148714073177d3c832de3f456b5e15952e44755cd841a4a4399b7`.
PyArrow 26.0.1 independently reads the Lean-produced Parquet and compares
the fields, STRING/UTF8 annotation and ordered values with that observation.
The native regression also checks both field orders, a reversed snapshot
order, and storage-class, Int32 and row-limit refusals.

```sh
roots='+Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Checks sqlite-projection-parquet-regression'
make check CHECK_TARGETS="$roots"
SILMARIL_REPLAY_MODULE=Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
python3.13 -I tests/formats/sqlite-projection-parquet/oracle.py
```

[checked]: ../../../Silmaril/Semantics/SQLite/Relational/Table/Defs.lean
[parquet]: sqlite-result-text-parquet.md
[thms]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Parquet/Projection/Thms.lean
[oracle]: ../../../tests/formats/sqlite-projection-parquet/oracle.py
