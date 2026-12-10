# Single-table SQLite view outputs

Import [ViewOutput.Thms](Thms.lean). The namespace is
`Silmaril.SQLite.Relational.Resolved.ViewOutput`.
[Definitions](Defs.lean) · [Lean examples](Examples.lean) · [Stock SQLite fixture](views.sql)

## Input and result

`Query` pairs [SelectWhere.Select1](../../SelectWhere/Defs.lean) with a
source name and its ordered column names. Both the projection and the
predicate refer to positions in that scope. `language step` uses the
[scalar AST and read traversal](../Generated/Defs.lean) and derives
query arity from the projection. Trigger-step syntax stays a parameter.

```lean
resolve? (r : Relations (language step)) (i : Fin r.tables.length)
    (name : String) (d : ViewDecl Query) : Option (View (language step))
```

Supply a resolved relation list for one database revision and the proposed
source table position. This instantiation of the existing
[ViewDecl](../../Catalog/Defs.lean) interprets an empty `columns` list as
omission of the CREATE VIEW name list. In that case it uses the supplied
SELECT labels. Otherwise the explicit names override those labels. The AST
retains both lists. Assume decoded, dequoted, NUL-free names.

| Layer | Checks and boundaries |
|---|---|
| Structural admission | `Admitted` checks the folded source name and every column in order. The view name must be fresh in the table, view and index namespace and outside the reserved prefix. Label and output counts must equal the projection width. Output names must be distinct under ASCII folding, with at least one output and no TRUE or FALSE name. |
| Output metadata | `column` inherits direct column affinity and effective collation. A named rowid alias uses BINARY. Ordinary ANY has NUMERIC affinity, STRICT ANY has BLOB affinity. Literals and the other scalar constructors in this AST have absent affinity and no inherited collation. A computed value may still be an integer, text or SQL NULL. |
| Catalog | A view has an entry named for itself and no tree. A trigger has its own name and names its target in tbl_name. There is no native GENERATED or STORED view kind. Preserve original sqlite_schema records and SQL separately, including on refusal. |
| SQLite admission | This profile starts with resolved positions and SELECT labels. It cannot show that SQL produced them. Refusal can mean that SQLite would rename outputs or defer an error. |
| Runtime | No execution, write-through, trigger firing, body name resolution, type coercion or collation implementation follows from the structural checks. |

## Laws

`resolve?_eq_some_iff` and `resolve?_eq_none_iff` characterize success
and refusal. For `b : Admitted r i name d` the following laws apply.

- `b.scopeWidth` and `b.reference` relate every position to the source.
  Given source `Table.WF`, `b.reference_iff` proves that each position is
  the unique match for that folded name. Equal widths alone are insufficient.
- `b.declaration`, `b.outputNames` and `b.projected` give the query,
  naming mode, exact output order and metadata at each position.
  `b.roundtrip` recovers the entire input declaration using `toDecl`.
- `b.wf` proves `View.WF`. `b.entries` appends exactly one view entry.
  `b.schemaWF` preserves `Schema.WF` for a trigger-free input schema.
- `b.target_spec` gives an INSTEAD OF target with the derived output width.
  `b.onlyInsteadOf` excludes BEFORE and AFTER targets matching the new
  name, including case variants.

A binding describes the supplied snapshot. Recheck it after DDL. A source
rename or same-width reordering can invalidate it. Type or collation changes
require rebuilding the outputs. The extension law does not transport old
triggers to the new relation list. Multiple sources, nested or circular
views, stars, compound output affinity, CAST, COLLATE and automatic label
generation require other profiles. No parser or file reader is added.

## Reproduce against SQLite 3.54.1

[Source pin](../../../../../../corpus/sqlite/releases.toml) ·
[Amalgamation](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
· [View names](https://sqlite.org/lang_createview.html)
· [View affinity](https://sqlite.org/datatype3.html#column_affinity_for_views_and_subqueries)
· [INSTEAD OF triggers](https://sqlite.org/lang_createtrigger.html#instead_of_triggers)

See sqlite3.c lines 110962, 112911 and 113120 for direct column references,
151832 and 151951 for output names and metadata, and 157486 for the width
diagnostic. The fixture compares `length(label)`, a NOCASE column and an
integer column. It also records two SQLite name rewrites and a view whose
incorrect width survives CREATE. The Lean examples check the corresponding
structures and refusals independently.

Run from the repository root. The SQL script prints 11. The remaining
commands check three specific errors on the same database.

```sh
set -eu
m=Silmaril.Semantics.SQLite.Relational.Schema
lake build --wfail +$m.ViewOutput.Examples +$m.Generated.Examples +$m.Resolved.Examples
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
d=$(mktemp -d)
cc "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
"$d/sqlite3" "$d/views.db" < Silmaril/Semantics/SQLite/Relational/Schema/ViewOutput/views.sql
refused() {
  if "$d/sqlite3" "$d/views.db" "$1" 2>"$d/error"; then exit 1; fi
  grep -F "$2" "$d/error"
}
refused "SELECT * FROM short" "expected 1 columns for 'short' but got 3"
refused "CREATE VIEW StOcK AS SELECT 1" "table StOcK already exists"
refused "CREATE TRIGGER wrong BEFORE INSERT ON sized BEGIN SELECT NEW.total; END" \
  "cannot create BEFORE trigger on view: sized"
```
