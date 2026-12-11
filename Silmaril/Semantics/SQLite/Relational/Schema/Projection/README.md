# Project one resolved table into the relational catalog

Import [Projection.Thms](Thms.lean). The namespace is
`Silmaril.SQLite.Relational.Resolved.Projection`. The input is a
[resolved declaration](../Resolved/Defs.lean) with a `Table.WF` proof.
The output is a [D2 TableSchema](../Defs.lean). The projection leaves
both APIs unchanged.

```lean
project? (t : Table L) (wf : t.WF) (fks : List (ForeignKey (Fin t.width))) :
  Option (TableSchema Affinity (L.expr (Fin t.width)))
```

## Admission and fidelity

The [decidable profile](Defs.lean) admits direct generated-column reads,
key collations that agree with declared column collations, no CREATE INDEX
and no supplied DEFAULT. `project?_eq_none_iff` means precisely that
this profile fails. For example, a valid acyclic generated chain can fall
outside the profile. `project?_eq_some_iff` characterizes the result by
`toTableSchema`, which takes the additional proof of `Supported t`.

| Observation | Guarantee |
|---|---|
| Column lookup | `findColumn_iff` uses ASCII folding on decoded names. D2's exact lookup of `normalize name` returns position `i` iff the resolved column there has the same `nameKey`. `resolve_key` recovers the original positions by name in term order, including repetitions. |
| Column and row metadata | `column_metadata` preserves declared type, optional collation spelling and NOT NULL. `row_metadata` preserves organization, generation storage and expression, ordered inputs and checks. Mode and width are unchanged. |
| Keys | `keys` preserves the PK and table UNIQUE keys as positional sequences. `CollationsAgree` compares every term with the effective column collation, including the BINARY default. Collation names do not supply executable semantics. |
| Foreign keys | `keys` preserves the caller's FK list verbatim. The caller must bind child positions to this table and normalize parent names. No declarations are inferred or transported from a different table. |

## What must stay alongside the projection

- Keep the database and revision, original table name and resolved declaration.
  `TableSchema` is the value of a catalog binding. A caller installing it
  must choose the right binding and check namespace collisions. It cannot
  recover original identifier spelling, constraint index slots, sort direction
  or AUTOINCREMENT policy from the projection.
- For an independent D2 table, first establish database/table identity and
  correspondence by actual column names, including any permutation. The
  lookup theorems concern the **newly projected** table. Equal widths do
  not justify reusing another table's positions or row getters.
- [D2 materialization](../../Table/Defs.lean) passes a generated expression
  its input values in dependency-list order. A later evaluator must relate
  those values to its scoped reads. No write, comparison, FK action, or
  expression evaluation equivalence is asserted.

## Next adapters

Start on the consumer side of a parsed CREATE TABLE or decoded schema row.
Check alias and PK origin before discarding syntax, retain the original
declaration and prove the column map. To admit created indexes, pair
`Table.indexDecl` with catalog entries and separate evidence that their
constraints hold. A catalog with heterogeneous widths also needs a common
expression carrier. Neither a DDL parser nor a record decoder lives here.

## Check

```sh
m=Silmaril.Semantics.SQLite.Relational.Schema.Projection
lake build --wfail +$m.Defs +$m.Thms +$m.Examples
```

The [examples](Examples.lean) use lists of reads to test metadata independently
of an interpreter.
