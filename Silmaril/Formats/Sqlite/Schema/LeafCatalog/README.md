# From a SQLite main file to a resolved schema

Import [Thms](Thms.lean). The namespace is
`Silmaril.Formats.Sqlite.Schema.LeafCatalog`. The [adapter](Defs.lean) consumes
the [packed catalog codec](../../File/LeafCatalog/README.md) and constructs
a [resolved schema](../../../../Semantics/SQLite/Relational/Schema/Resolved/README.md).
The dependency runs from Formats to Semantics.

## Entry points

- `inspect : Bytes → Inspection` keeps the input for every outcome.
  `report.result` is `Except Refusal (Admission report.source)`. On success,
  use `a.schema` together with `a.bindings` for names, roots and original SQL
  and `a.snapshot` for reader metadata and logical tables.
- `admit` first calls `File.LeafCatalog.decode`, which reads **all** tables.
  An unsupported data record can therefore prevent schema admission.
  `bind?` consumes a single `Integrity.SchemaRow` independently. It uses
  `File.LeafCatalog.columns?` and checks exact regeneration by `schema?`.
  A single binding makes no file-wide claim.
- `Inspection.catalogCursor?` opens the existing [rowid cursor](../../BTree/Rowid/Defs.lean)
  on page 1, independently of admission. Use `Cursor.next` and the returned
  encoding with `Record.Parsed.values?`. Keep the raw record if text cannot
  be decoded. In particular, SQL NULL survives before the narrower
  `SchemaRow.ofRecord?` projection. Even if the cursor cannot open or
  finish, `inspect_source` guarantees the original bytes remain available.
  Failure never produces a partial or empty replacement schema.

## Admitted profile and guarantees

Supply a consistent, sidecar-free snapshot. The codec requires its exact
format-4 UTF-8 rollback header and packed 512-byte leaves, with catalog
rowids 1 through N and table roots 2 through N+1. Only canonically quoted
ordinary STRICT tables are admitted. All six strict types, NOT NULL and
an optional inline INTEGER PRIMARY KEY at any column position are covered.
Exact regeneration excludes even the codec's legacy unquoted sample.

| Evidence | Meaning |
|---|---|
| `Admission.decoded`, `covers`, `roots`, `entries`, `wellFormed` | The existing reader returned this snapshot. All its schema rows occur in order, roots are distinct and the resulting `Resolved.Schema` is structurally well-formed. |
| `Binding.parsed`, `column`, `organization`, `primaryKey`, `noIndexes` | Preserve declaration order, names, strict types and nullability. Each column is supplied without a default. There are no generated reads or index terms. The PK is absent or the single alias. |
| `Binding.alias_iff`, `aliasRead`, `readerColumn_eq`, `roundtrip` | The layout agrees exactly with the parsed alias flag. At that position the reader maps a physical NULL to the signed tree key and rejects other slots. All resolved read descriptors equal the parsed ones. Rendering them with the retained root recovers the whole original row. |
| `Binding.wf`, `supported` | This particular table admits the [D2 projection](../../../../Semantics/SQLite/Relational/Schema/Projection/README.md). Resolution itself produces the richer schema. |

These are soundness statements relative to the existing parser and reader.
The fixtures compare selected observations with stock SQLite. There is no
general SQLite equivalence, completeness, integrity or recovery theorem.

## Missing features

- Arbitrary quoting, whitespace and type spellings, dynamic tables, indexed
  or composite PK, inline DESC, AUTOINCREMENT, WITHOUT ROWID, DEFAULT,
  COLLATE, CHECK, UNIQUE constraints, FK declarations and generated columns.
- Separate indexes of every origin, expressions, predicates, views, triggers,
  virtual/shadow tables, internal objects, TEMP and attached databases.
- Larger or fragmented pages, interior/overflow trees, nonsequential roots,
  freelists and WAL for admission. Diagnostic cursor support can be wider.

To widen the profile, consume a richer parsed declaration that retains
constraint origin, term metadata and expression reads. Reconcile the full
catalog, including NULL-SQL rows, before attaching indexes. The immutable
session read layout discards some constraints and cannot establish their
absence. Keep FK parent binding in the FK layer.

## Pinned fixtures

[Checks](Checks.lean) executes the adapter on ordinary files written by
[SQLite 3.54.1](../../../../../corpus/sqlite/releases.toml). SHA-256 of
the amalgamation's sqlite3.c is
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.

| Image | Observation | SHA-256 |
|---|---|---|
| strict.db | Two tables, alias in slot 1, negative key, compact REAL, STRICT ANY and a shadowed rowid spelling | `736b8303b02389829bd2a7c93ff43321506242201cb92fb485c37b1c948007a4` |
| generated.db | Packed pages, STORED expression refused at root 2 | `4a651fac669cd14c1a5a1e7277eed81f3cc26ce939d4e3e8836e5ed15227e5c9` |
| richer.db | Freeblock on page 1. Cursor recovers all four rows including generated DDL, a NULL-SQL autoindex and a partial expression index | `1cbf10c82e2a3c6dcaf4f6d8b6f092489c50d4f265d393cf0abc71c0db11fd17` |

Run from the repository root. The [SQL script](data/fixtures.sql) prints the
catalog and read observations and runs integrity_check on each database.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Schema.LeafCatalog.Checks
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
p="$PWD/Silmaril/Formats/Sqlite/Schema/LeafCatalog/data"
d=$(mktemp -d)
cc -DSQLITE_ENABLE_FTS5 "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
(cd "$d" && ./sqlite3 :memory: < "$p/fixtures.sql")
for f in strict generated richer; do cmp "$p/$f.db" "$d/$f.db" || exit 1; done
```
