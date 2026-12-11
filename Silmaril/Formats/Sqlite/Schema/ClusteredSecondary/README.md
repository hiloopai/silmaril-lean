# Binding a clustered owner and one secondary tree

Import [`Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Thms`](Thms.lean).
[Definitions](Defs.lean) · [Owner](../Clustered/README.md) · [Locator](../../../../Semantics/SQLite/Relational/Schema/SecondaryLocator/README.md)

## Declaration boundary

`ClusteredSecondary.bind s` takes only a [WholeImage snapshot](../../Integrity/WholeImage/Defs.lean).
Its catalog must contain the owner followed by one explicit nonunique index.

```sql
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID
CREATE INDEX "i" ON "t"("v", "a")
```

The other supported index is `CREATE INDEX "i" ON "t"("a", "b")`.
Identifiers may vary within the shared identifier grammar. The owner and
index names must be ordinary and distinct under ASCII folding. The three
column names must also be distinct. Both keys use effective BINARY ASC.
The column v may be NULL.

Quoted fragments and the catalog index name suggest candidates. Both
five-field records must equal the complete renderings, including object
kinds, owners, signed roots and SQL. The index SQL and resolved terms use
the same ordered column key. Only the column-term constructor is reused
from IndexMetadata. No PRAGMA result, portable descriptor, caller-provided
slot map or assembly enters the binder. Equivalent SQL with other
formatting, explicit sort or collation clauses, expressions, predicates,
constraint indexes, NULL SQL and other catalog orders are outside this profile.

## Evidence for a consumer

- `Owner.ofSingleton` projects the existing singleton binding into a
  common declaration and root witness. `Owner.singleton_rows` preserves
  its row projection. The singleton binder still refuses two objects.
- `Binding.catalog` gives the complete decoded catalog, both declarations
  and both `assembleImage` equations on the same parsed image. Each
  `TreeAt` is present in the forest, rooted above page 1 and of index
  family. `Binding.separate` distinguishes the roots. The snapshot carries
  physical layout and ownership checks.
- `Binding.wf`, `entries` and `selected` connect the extended owner to its
  two catalog objects and the plan selected by `SecondaryLocator.plan?`.
  `Secondary.layout` gives the ordered suffix and slots. `Binding.project_eq`
  gives the expected complete value list for any supplied owner row.

| Declared key | Auxiliary fields | Complete values | PK slots in (b,a) order |
|---|---|---|---|
| a, b | none | a, b | 1, 0 |
| v, a | b | v, a, b | 2, 1 |

Inspect `b.owner.primary.tree.assembly.entries` and
`b.secondary.tree.assembly.entries` in traversal order. `b.owner.rows?`
uses the original `Clustered.row?` on every primary entry. Decode secondary
index records with `Record.decode? .utf8`. Retain the entries when decoding
or width checks fail. For a list of decoded values, `b.plan.gather?`
checks exact width and selects the PK slots. The following law applies
`SecondaryLocator.Plan.recover_pk`.

```lean
theorem Binding.recover_pk (b : Binding s) (values : List Value) (r : Clustered.Row)
    (h : values = b.project r) :
    b.plan.gather? values = Clustered.projection.primaryKeyTuple? r.physical
```

The hypothesis concerns the whole record. The theorem does not establish
that r occurs in the primary tree. A downstream checker must establish row
correspondence, multiplicity and ordering separately. Binding does not
compare entries, issue diagnostics, authorize a rebuild or change any
existing admission path. Rebind each image independently.

## Pinned controls

The [driver](../../../../../tests/formats/sqlite-clustered-secondary/check.py)
checks the [stock SQLite 3.54.1 pin](../../../../../corpus/sqlite/releases.toml),
three image hashes, both complete catalog records and every index_xinfo row.
[Lean controls](../../../../../tests/formats/sqlite-clustered-secondary/Check.lean)
compare the assembled records in independent traversal orders. The fixtures
use leaf pages. Stock VACUUM after setting auto_vacuum to INCREMENTAL
moves roots (2,3) to (3,4).

| Control | Result |
|---|---|
| Extra or missing object | Catalog refusal |
| Wrong owner, PK order, index order, DESC, collation or WHERE | Declaration refusal |
| Missing or shared root | Physical read stops before binding |
| Table-family page at either root | Family refusal |
| Change final (22,5,4) to (22,5,6) | Binds, gathers absent PK (6,5) |
| Change final (22,5,4) to (23,5,4) | Binds, gathers original PK (4,5) despite stale v |
| Replace three-field secondary records with two-field records | Binds, gathering fails |

Stock quick_check returns ok for both value edits. Stock integrity_check
reports `row 3 missing from index i` for each. These are observations
on the edited files. Neither message is produced by the Lean binder.

Run the new and singleton regressions from the repository root.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Thms \
  +Silmaril.Formats.Sqlite.Schema.SecondaryLocator.Checks +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms
python3 -I tests/formats/sqlite-clustered-secondary/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-clustered/check.py "$tmp/sqlite3"
```
