# Recovering an inline primary key from a stored declaration

Import [`Silmaril.Formats.Sqlite.Schema.InlinePrimary.Thms`](Thms.lean).
[API](Defs.lean) · [Proofs](../../../../Proofs/Formats/Sqlite/Schema/InlinePrimary.lean) ·
[Resolved model](../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)

## Information lost in the read layout

[ImmutableSchema.parse](../../../../../tools/sqlite-lean/SqliteCreate/Session/ImmutableSchema.lean)
parses inline direction internally. Its public layout retains just the
rowid alias flag for the primary key. The following separate files
produce identical layouts, down to column metadata and root.

```sql
CREATE TABLE "t"("payload" TEXT, "k" INT PRIMARY KEY) STRICT
CREATE TABLE "t"("payload" TEXT, "k" INT PRIMARY KEY DESC) STRICT
```

Both have identical table_xinfo and a NULL-SQL constraint index at
root 3. The first index_xinfo term changes from ascending to descending.
Inline INTEGER PRIMARY KEY DESC and a plain INTEGER column also have
identical read layouts, although only the former has an indexed PK.
The adapter refuses WITHOUT ROWID. Its intended job is reading rowid
records. Converting its result alone would lose declaration information.

## Checked fragment

```lean
elaborate (format : Nat) (row : Integrity.SchemaRow) (cols : Columns) :
    Except Stop (Elaboration format row cols)
```

Keep the original catalog row. Supply candidate columns in declaration
order as `List (Column Affinity .strict)`. The finite search regenerates
the entire SQL using the [existing column renderer](../../File/LeafCatalog/Defs.lean).
It tries four alternatives per position. The only PK spellings are bare
inline PRIMARY KEY and PRIMARY KEY DESC. The ending is STRICT or
STRICT, WITHOUT ROWID. Columns can use any of the six STRICT types
and an explicit NOT NULL before the key clause. The profile requires
quoted simple identifiers and the renderer's exact spacing and case.

| Successful elaboration e | Guarantee |
|---|---|
| `modern`, `owner`, `ordinary`, `plain`, `names` | Format 4, matching ordinary table owner, root above page 1, valid names distinct under folding, no collation overrides |
| `source_iff` | For these columns, a position, direction and tree choice render the original SQL iff they equal `e.primary` |
| `columns`, `primaryKey`, `tree` | Owner, supplied declarations and complete ordered BINARY key agree with `e.table L` |
| `alias_iff`, `alias_entries`, `indexed`, `clustered` | Exact layout alternatives and implied catalog entries |
| `wf`, `fragmentWF` | Well-formed table and ordinary schema fragment for any expression/statement language L |

Stop reasons distinguish format, owner, invalid columns, no exact
declaration and multiple matches. Unsupported SQL such as table-level
keys, explicit ASC, COLLATE, AUTOINCREMENT, generated columns and
additional constraints has no matching rendering. The original SQL
remains in the input. There is no fallback to the alias flag.

## Storage choices

| Inline key | Rowid | WITHOUT ROWID |
|---|---|---|
| INTEGER PRIMARY KEY | Ordinary alias, no PK index row | Clustered ascending |
| INTEGER PRIMARY KEY DESC | Separate descending PK index | Clustered descending |
| Other STRICT types | Separate index in declared direction | Clustered in declared direction |

Clustering gives an index-family table root and no separate PK catalog
row. SQLite can still expose the primary index through index_list and
index_xinfo. An indexed rowid PK uses slot zero in this fragment.
Explicit NOT NULL is preserved separately from the implicit non-NULL
logical PK requirement. A rowid alias can report notnull=0.

[SQLite 3.54.1 source](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
distinguishes inline and table constraints in rules 39 and 68
(lines 184713 and 184795). See alias selection (128677–128745),
clustered conversion (129250–129312) and the DESC mask (131055–131057).

## Evidence boundary and tests

The checker accepts a decoded row, format and candidate list. It proves
unique selection for that list and exact rendering. It does not prove
a general SQL parse, discovery of all columns, header provenance,
tree family on disk, companion index existence or whole-catalog coverage.
Bind those facts separately on the same image. Re-elaborate after DDL.

[Stock controls](../../../../../tests/formats/sqlite-inline-primary/check.py)
reopen the files and check catalog SQL, table_xinfo, index_list,
index_xinfo, page kind and rowid alias behavior. The [Lean driver](../../../../../tests/formats/sqlite-inline-primary/Check.lean)
reads all catalog rows with the shared cursor, preserving NULL-SQL
companions. The session parser supplies column hints. For clustered
examples the test removes just the unsupported trailing option for
hint discovery. The checker always receives the untouched row and
does not import that executable parser.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.InlinePrimary.Thms \
  +Silmaril.Formats.Sqlite.BTree.Rowid.Defs +SqliteCreate.Session.ImmutableSchema
python3 -I tests/formats/sqlite-inline-primary/check.py "$tmp/sqlite3"
```
