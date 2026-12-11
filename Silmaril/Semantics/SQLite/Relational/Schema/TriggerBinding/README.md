# SQLite trigger declarations with scalar SELECT steps

Import [TriggerBinding.Thms](Thms.lean). Names are in
`Silmaril.SQLite.Relational.Resolved.TriggerBinding`.
[Definitions](Defs.lean) · [Lean examples](Examples.lean) ·
[SQLite fixture](triggers.sql) · [Expected trace](expected.txt)

## Profile

`Declaration` instantiates [TriggerDecl](../../Catalog/Defs.lean) with
[SelectWhere.Expr](../../SelectWhere/Defs.lean) over
[Substitution.ColumnRef](../../Substitution/Defs.lean). Each body expression
stands for one `SELECT expr` without FROM. The guard is the WHEN expression.
The [point-read statement](../../Statement/Defs.lean) requires a bind slot.
The [writable VM statements](../../../../../Machine/SQLite/VirtualMachine/Writable/Compile/Defs.lean)
and [session statements](../../../../../../tools/sqlite-lean/SqliteCreate/Session/Database.lean)
have no expression position for OLD/NEW. This profile adds no statement
constructors. Never project arbitrary statements to their scalar reads
and claim to preserve the body.

```lean
resolve? (s : Schema language) (t : Target s.relations) (name : String)
    (d : Declaration) : Option (Trigger s.relations)
```

Use one database revision, decoded NUL-free identifiers and a proposed
target. `language` specializes [ViewOutput.language](../ViewOutput/README.md)
to scalar SELECT steps. Keep the input declaration, catalog record and
source SQL on either outcome. The resolved trigger uses positions and
loses the original casing of individual references.

## Capability matrix

| Layer | Checked or observed | Limits |
|---|---|---|
| Catalog | `Admitted.header` preserves the event, including the whole OF list, and checks timing. `Admitted.entry` gives target agreement under ASCII folding. `Admitted.schemaWF` adds one trigger to a well-formed schema, keeping existing triggers and the separate trigger namespace. | SQLite can retain ON-clause casing in tbl_name. The resolved entry uses the relation's spelling. No raw-record or SQL equivalence. |
| Named reads | `image?_iff`, `bind?_iff` and `Admitted.reference_iff` identify each event image and target column. INSERT has NEW, DELETE has OLD, UPDATE has both. INSTEAD OF uses view outputs. | Qualified names only. Implicit rowid, nested scopes, queries with FROM, DML, RAISE, TEMP and cross-database references are outside the profile. |
| Structure and refusal | `resolve?_eq_some_iff`, `resolve?_eq_none_iff` and `refuse_read` characterize binding. `Admitted.program` preserves the guard and ordered nonempty steps by reference substitution. | Structural refusal can precede an engine error. No parser, name-token or CREATE conformance proof. |
| UPDATE OF | `updateOf_names` recovers the spelling list, including duplicates. `lookup?_none` identifies misses. `overlap_iff`, `overlap_unknown` and `unknown_only` relate overlap to named SET positions. | Assignment legality, row matches, WHEN, permission to write shadow tables, trigger ordering, recursion and effects remain separate. |

`Admitted` requires the proposed target and timing to match, nonreserved
names, a fresh trigger name and a nonempty target with distinct folded
column names. Each guard and body occurrence must bind, including skipped
operands. `Admitted.exactRead` proves that the total substitution used by
`Expr.mapRef` agrees with `bind?` on every read. `Admitted.independent`
proves that its value outside those reads cannot affect the resulting AST.
For individual lookups use `bind?`.

## UPDATE OF and schema changes

`updateOf t cols` pairs each spelling with its optional position. In
`TriggerEvent.update []` there is no OF clause. That wildcard matches
every assignment list. A nonempty list of unknown names matches **no
named assignment**. Dropping misses before testing for the wildcard would
change the meaning. `Overlap` checks SET targets, including assignments
of the current value. It says nothing about whether the body runs.

A miss means absent from declared columns or view outputs. SQLite can
also match `UPDATE OF rowid` against an implicit rowid assignment.
The fixture exercises this excluded case. Rebind after DDL. Adding
`ghost` makes a previously dormant OF clause match on the next update.

## Pinned controls

[SQLite 3.54.1](../../../../../../corpus/sqlite/releases.toml) ·
[Amalgamation](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c) ·
[CREATE TRIGGER](https://sqlite.org/lang_createtrigger.html)

See sqlite3.c lines 111022–111081 for OLD/NEW, 159164 for retaining OF
names and 159665–159673 for comparison with the SET list. The fixture
checks catalog rows and compares the stock shell's statement trace.
A matching trigger appears even when its WHEN condition is false or
NULL and the body is skipped. The fixture avoids relying on relative
firing order. Four invalid references survive CREATE. EXPLAIN of
matching DML fails during preparation without executing the DML.
Updating a different column still prepares. These are independent
engine observations.

Run from the repository root. The trace ends with seven SQL assertions.

```sh
set -eu
m=Silmaril.Semantics.SQLite.Relational.Schema
lake build --wfail +$m.TriggerBinding.Examples +$m.ViewOutput.Examples +$m.Generated.Examples +$m.Resolved.Examples
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
p=Silmaril/Semantics/SQLite/Relational/Schema/TriggerBinding
d=$(mktemp -d)
cc "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
"$d/sqlite3" "$d/t.db" < "$p/triggers.sql" > "$d/actual.txt"
diff -u "$p/expected.txt" "$d/actual.txt"
refused() {
  if "$d/sqlite3" "$d/t.db" "EXPLAIN $1" > /dev/null 2>"$d/error"; then exit 1; fi
  grep -F "no such column: $2" "$d/error"
}
refused 'INSERT INTO counter(a) VALUES(0)' OLD.a
refused 'DELETE FROM counter' NEW.a
refused 'UPDATE counter SET a=3' NEW.missing
refused 'INSERT INTO v VALUES(3)' NEW.b
"$d/sqlite3" "$d/t.db" 'EXPLAIN UPDATE counter SET b=b' > /dev/null
```
