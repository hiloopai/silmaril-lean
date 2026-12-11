# Generated-column dependencies from the scalar AST

Import [Generated.Thms](Thms.lean). The namespace is
`Silmaril.SQLite.Relational.Resolved.Generated`.
[Definitions](Defs.lean) · [Examples](Examples.lean) · [SQLite fixture](generated.sql)

The general [schema model](../Resolved/README.md) allows each AST provider
to report its own column reads. `Generated.language arity step` fixes
the scalar syntax to [SelectWhere.Expr](../../SelectWhere/Defs.lean).
For this profile there is no independently supplied read list. Query
arity and trigger-step syntax remain parameters.

## What is checked

| Layer | Coverage |
|---|---|
| Syntax | Literals, scoped columns, equality, NOT, AND, OR, typeof, length and ifnull. `reads` traverses every operand in order, retaining repetitions. |
| Structural well-formedness | `depends_iff` identifies the edges checked by `Source.Ranked`. `no_self_read` and `Table.WF.wellFounded` exclude self-reference and cycles, including through operands that can be skipped. |
| Logical row equations | `cell?` applies the existing scalar evaluator and bounded declared-type write coercion. `Satisfies` requires every generated position to contain its successful result. SQL NULL is a value. Failure yields no solution at that position. |
| File and SQL admission | Unchanged. No new DDL parser, name resolver, file reader or generated-column execution path. |

`reads_mapRef` preserves the occurrence list under renaming.
`mapRef_eq_iff` characterizes when substitutions give identical syntax.
In particular, `mem_reads_iff` tests whether marking a single reference
changes the AST. This proves exact **syntactic** coverage. It does not
say that changing its value must change the result. Under fixed function
meanings, `eval_congr` proves that agreement on the reads gives equal
results for the [existing evaluator](../../SelectWhere/Thms.lean), including
errors.

`unique` proves **at most one** completed row for the same supplied
cells, well-formed declaration and meanings. It uses well-founded induction
over generated dependencies, including forward references and mixed
VIRTUAL/STORED chains. The relation covers chains beyond the single layer handled by
[D2 materialization](../../Table/Defs.lean). Agreement with D2's ordered
input-list evaluator would need a separate proof. The theorem gives no
existence guarantee, execution order or proof of storage conformance.
Supplied-cell constraints, key validity and actual STORED readback remain
separate. Functions outside the fragment, SQL admission and deterministic
function registration require other evidence.

## Pinned example and negative controls

[SQLite 3.54.1](../../../../../../corpus/sqlite/releases.toml) stores
`saved AS (ifnull(live,7))` before its VIRTUAL input
`live AS (ifnull(raw,raw))` in declaration order. The script checks
the column kinds, NULL fallback and preservation of padded text in
STRICT ANY. The Lean examples prove the corresponding row equations,
uniqueness for NULL input, and rejection of a wrong STORED value.

The examples also reject a self-read in an unused branch and a mixed
two-column cycle. On the pinned engine the mixed cycle survives CREATE
TABLE. Preparing the INSERT reports a generated column loop. See the
dependency walk in [sqlite3.c](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
at lines 139684–139710 and the [generated-column restrictions](https://sqlite.org/gencol.html#limitations).
The Lean statements concern resolved syntax. The SQL fixture is an
independent comparison, with no claim about parser or runtime equivalence.

Run from the repository root. The positive script prints 5. The negative
test checks the specific diagnostic and verifies that no row was written.

```sh
set -e
m=Silmaril.Semantics.SQLite.Relational.Schema
lake build --wfail +$m.Generated.Examples +$m.Resolved.Examples
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
d=$(mktemp -d)
cc "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
"$d/sqlite3" "$d/test.db" < Silmaril/Semantics/SQLite/Relational/Schema/Generated/generated.sql
if "$d/sqlite3" "$d/test.db" 'INSERT INTO cycle(raw) VALUES(12)' 2>"$d/error"; then exit 1; fi
grep -F 'generated column loop' "$d/error"
test "$("$d/sqlite3" "$d/test.db" 'SELECT count(*) FROM cycle')" = 0
```
