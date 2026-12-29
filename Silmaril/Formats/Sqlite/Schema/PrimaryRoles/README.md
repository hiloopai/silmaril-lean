# Binding primary roles to one SQLite image

Import [PrimaryRoles.Thms](Thms.lean).
[Definitions](Defs.lean) · [Proofs](../../../../Proofs/Formats/Sqlite/Schema/PrimaryRoles.lean)

## Inputs and selection

Start with a successful [WholeImage.read](../../Integrity/WholeImage/Defs.lean)
snapshot s. Use the table's decoded `Integrity.SchemaRow` and
`s.free.image.header.schemaFormat` for the existing
[primary declaration checker](../PrimaryDeclaration/README.md).
The two calls below take the respective successful results e.

```lean
PrimaryRoles.bind s row e.resolution (.tableKey e)
PrimaryRoles.bind s row (PrimaryDeclaration.ofInline e) (.inlineKey e)
```

The binder accepts a resolution r and source evidence for the same
format, row, columns and clause. It selects existing forest objects.
It never parses SQL, reassembles trees, requires a particular catalog
order or accepts a portable root list.

`b.selected` requires exactly one object named like the owner under
ASCII folding. `b.identity` requires its five-field record to decode
to the exact checked row, including stored SQL and numeric root.
`b.root` and `b.kind` identify that assembly's root and family.
An independently checked SQL string with an extra space cannot replace
the stored string.

| Declaration role | Owner tree | Separate PK catalog row | Theorem |
|---|---|---|---|
| INTEGER rowid alias | table | absent | `b.aliased` |
| Indexed rowid primary | table | exactly one, index tree | `b.indexed` |
| WITHOUT ROWID primary | index | absent | `b.clustered` |

The theorems identify the [Resolved catalog entries](../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)
of `r.table L`. This declaration has one primary key and no UNIQUE
constraints. Its only possible automatic index row occupies slot zero.
Check that reserved name across the whole namespace, including wrong
kinds and owners. Also consider any NULL-SQL or reserved autoindex
name on an index of this owner. `b.candidates` checks multiplicity.
`b.candidate_iff` characterizes all such non-owner objects.

`IndexAt.record` requires the exact index name, owner, signed root and
SQL NULL. The text-only `SchemaRow.ofRecord?` cannot decode this row.
`IndexAt.root`, `.family` and `.separate` link it to a different
index-family root above page 1. `IndexAt.fields` and `b.owner_fields`
discharge the resolved SQL/root field expectations.

## Identity, ownership and coverage

Use `b.owner.2.assembly` and, when present, `b.companion`'s second
component for the already-read trees. For any `o ∈ b.objects`,
`b.onImage` gives the file parse, page-1 assembly, complete decoded
catalog, membership, root selection and object assembly equations.
`b.disjoint` uses [snapshot ownership](../../Integrity/WholeImage/Thms.lean)
to exclude a shared B-tree page claim between the two roles, including
their roots. Global page accounting, overflow and pointer-map evidence
remain with the snapshot.

```lean
b.partition    : (b.objects ++ b.remaining).Perm s.forest.objects
b.coverage_iff : b.objects.Perm s.forest.objects ↔ b.remaining = []
```

`b.objects` is in role order. `b.remaining` preserves unselected
occurrences in catalog order. **No PK companion** still permits
explicit indexes on the owner. Their SQL, roles and contents are
uninterpreted here. To claim complete coverage, discharge the empty
remainder premise or account separately for every remaining occurrence.

The snapshot admits a bounded physical profile of rooted tables and
indexes. Its existing file, header, layout, resource and ownership
requirements still apply. The caller must exclude concurrent changes
and hot journals. A binding makes no assertion about row values,
record correspondence, key order or SQLite integrity. Rebind after
any image change. There is no observer, writer or admission change.

## Controls

The [stock driver](../../../../../tests/formats/sqlite-primary-roles/check.py)
checks SQLite 3.54.1's source ID, reopens eight databases, and checks
sqlite_schema, leaf families and rowid behavior. The table-level DESC
alias, inline DESC index, composite rowid index and clustered composite
each run alone and with three extra objects. In mixed files the owner
moves from root 2 to 4 and its companion, when present, from 3 to 5.
Another table, its UNIQUE autoindex and the owner's explicit index
remain unselected.

The [Lean driver](../../../../../tests/formats/sqlite-primary-roles/Check.lean)
checks the roles, remainders and stops. Fourteen scratch copies exercise
the following boundaries.

| Control | Result |
|---|---|
| Root 1 or shared root | Physical catalog or ownership stop |
| Wrong owner or companion family | Binding family stop |
| Changed companion name, owner, type or NULL replaced by empty text | Companion record stop |
| Missing, duplicate or unexpected companion | Companion count stop |
| Folded owner collision | Owner count stop |
| Empty PK index beside a populated table | Roles bind, contents unchecked |

The two additional in-memory controls supply a separately source-checked
row with changed SQL or root. Each stops at owner identity.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Thms +SqliteCreate.Session.ImmutableSchema
python3 -I tests/formats/sqlite-inline-primary/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-primary-declaration/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-primary-roles/check.py "$tmp/sqlite3"
```
