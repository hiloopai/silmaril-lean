# Resolving a primary key while retaining its declaration form

Import [PrimaryDeclaration.Thms](Thms.lean).
[Definitions](Defs.lean) · [Proofs](../../../../Proofs/Formats/Sqlite/Schema/PrimaryDeclaration.lean) ·
[Resolved tables](../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)

## Structural contract

```lean
resolve (fmt : Nat) (owner : String) (cols : InlinePrimary.Columns)
    (c : Clause cols.length) : Except Stop (Resolution fmt owner cols c)
```

The input describes one ordinary STRICT table in schema format 4, with
supplied columns in declaration order, optional explicit NOT NULL,
implicit BINARY collation and just one primary constraint. Use
`Clause.onColumn` for an inline key attached to a column position.
Use `Clause.onTable` for a nonempty `Key (Ordered String)` in constraint
order. Directions are effective ASC/DESC. The clause records the
organization through `TreeKind` (.table for rowid, .index for WITHOUT ROWID).

For a successful result `r`, the central law is

```lean
r.terms : List.Forall₂ (Binds cols) (c.terms cols).columns r.key.columns
```

At each ordinal, a column's ASCII-folded name matches the term iff its
position equals the resolved position. Collation and direction agree
exactly. The resolver looks up each named term once. Consumers reuse
`r.key` and `r.table L` for any expression/statement language L.
`r.distinct` excludes repeated positions. `r.selected` and `r.unique`
identify the unique successful result for the same inputs. `r.wf` gives
`Resolved.Table.WF`. Use `r.alias_iff`, `r.alias_key`, `r.indexed` and
`r.clustered` for the layout, effective primary key and expected entries.

Stops distinguish format, invalid or reserved owner, invalid or ambiguous
column declarations, unknown key names, nonbinary terms and repeated
positions. The structural input has no representation of extra constraints,
AUTOINCREMENT, conflict policies, defaults, expressions or generated columns.
A source adapter must refuse these before constructing this fragment.

## SQLite 3.54.1 controls

The six files have columns `a INTEGER, v TEXT, b INT` at positions
0, 1 and 2. Column spelling in the table constraint tests name folding.

| Declaration | Rowid layout | WITHOUT ROWID key |
|---|---|---|
| Inline `a INTEGER PRIMARY KEY DESC` | Separate PK index, 0 DESC | 0 DESC |
| Table `PRIMARY KEY("A" DESC)` | Alias at 0, logical ASC | 0 DESC |
| Table `PRIMARY KEY("B" DESC, "A")` | Separate PK index, 2 DESC then 0 ASC | 2 DESC then 0 ASC |

The alias keeps DESC in `r.key`. Its `Table.primaryKey?` is ascending.
Inserting a=73 into fresh rowid tables yields rowid 73 for the alias and
1 for the indexed cases. For the composite PK, table_xinfo reports PK
ordinals 2, 0, 1 in column order. Index_xinfo lists b, a followed by
the auxiliary rowid or the payload v, depending on organization.

Only the indexed rowid layout expects a separate sqlite_schema row
(`sqlite_autoindex_t_1` for owner t). `constraint_fields` characterizes
its admissible fields for a supplied root number as root > 1 and SQL
NULL. Clustered primary keys appear in index_list without such a row.
No theorem establishes that a companion row exists or that a physical
root has the expected family. Explicit NOT NULL remains a declaration
fact even when STRICT primary-key rules imply non-null values.

[SQLite source](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
rules 39 and 68 (lines 184713 and 184795) pass different sort-order
arguments to sqlite3AddPrimaryKey (128677–128745). The table form passes
zero and retains the term's flags in the list. Clustered conversion
(129250–129298) restores the direction and can remove redundant terms.
A seventh file demonstrates this normalization. The resolver deliberately
refuses that case. SQLite also rejects an unknown name.

## Source evidence and the next adapter

* The [point-read tokenizer](../../../../Machine/SQLite/Tokenizer/Defs.lean)
  folds words and lacks DDL punctuation. The session
  [Frame](../../../../../tools/sqlite-lean/SqliteCreate/Session/Input.lean)
  retains trimmed diagnostic SQL and a separate parser body.
  [Statement.create](../../../../../tools/sqlite-lean/SqliteCreate/Session/Database.lean)
  has no ordered table constraint or storage choice.
* [ImmutableSchema.parse](../../../../../tools/sqlite-lean/SqliteCreate/Session/ImmutableSchema.lean)
  omits inline sort direction from the returned layout and refuses the
  table constraints and clustered forms tested here.
* The [pinned Lemon grammar](../../Grammar/Lemon/Pinned/Input.lean)
  distinguishes the two forms. Its productions alone do not relate
  a complete stored SQL string to a Lean declaration.

Keep the original `Integrity.SchemaRow` even on refusal.
`CatalogEvidence fmt row cols c` is separate from
`Resolution fmt row.name cols c`. For an existing
[InlinePrimary.Elaboration](../InlinePrimary/README.md) e,
`CatalogEvidence.inlineKey e` witnesses the exact row,
`CatalogEvidence.inline_sql` proves SQL equality, and
`inline_table e L` proves `(ofInline e).table L = e.table L`.

`no_table_evidence` proves the current evidence type cannot certify
table-level SQL. The controls supply those clauses independently.
A future adapter should add a witness of complete parsing of row.sql,
including owner, columns, options and ordered terms, and replace that
negative theorem. It can then call the same resolver. DDL changes
require fresh evidence. No catalog, runtime or image admission changes.

## Reproduce

The [stock driver](../../../../../tests/formats/sqlite-primary-declaration/check.py)
checks the source ID, reopens the files and compares catalog and PRAGMA
results. The [Lean driver](../../../../../tests/formats/sqlite-primary-declaration/Check.lean)
checks the structural results, inline bridge and source refusals.
Kernel examples exercise the old format, ambiguous column declarations,
unknown and repeated references and a nonbinary term.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms \
  +Silmaril.Formats.Sqlite.BTree.Rowid.Defs +SqliteCreate.Session.ImmutableSchema
python3 -I tests/formats/sqlite-inline-primary/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-primary-declaration/check.py "$tmp/sqlite3"
```
