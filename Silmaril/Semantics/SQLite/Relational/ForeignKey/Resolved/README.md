# Binding foreign keys to a resolved SQLite schema

Build with `lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Examples`.

In `Silmaril.SQLite.Relational.ForeignKey.Binding`, `fromCatalog?` reads an
explicit declaration from `TableSchema.foreignKeys` at a D2 catalog table
name and FK slot. Supply both catalogs for the same database, using the
D2 catalog's exact table key. The bridge resolves names in the
[resolved schema](../../Schema/Resolved/Thms.lean) using `nameKey`.
The lower-level `lookup?` also accepts an omitted parent list. Its caller
must associate the supplied source schema with the child table name.

`table_name` and `table_wf` justify a successful table lookup in a
well-formed schema. `bind_iff` characterizes the returned pairs by ordered
child names, the parent key and its collations, equal arity and distinct
parent positions. `parent_iff` includes primary keys with no secondary tree,
created unique indexes and constraint indexes. Hidden rowid spellings cannot
stand in for a declared name.

`catalog_binding` connects a successful binding to the D2 table lookup,
FK slot, both resolved table lookups, ordered child names and parent target.
On the shared explicit domain, `common_parent` proves that the resolved
table has the requested name and that the returned parent positions name
the same columns, in FK order, as D2's `ForeignKey.resolveParent`. The
example resolves D2 positions [0, 1] to [1, 0] and rejects a renamed
table or missing column. Acceptance in one resolver does not imply
acceptance in the other.

`candidate_origin` distinguishes a primary key from an index witness
and uses `Table.candidate_unconditional` for uniqueness and absence of
a partial predicate. Collation and permutation checks still apply to
explicit references. No total projection to `TableSchema` is assumed.
Resolved tables may contain generated-column chains outside D2's model.

Use `Bound.pairs` as comparison components. The getters for the two row
types take positions in their respective **resolved** tables. A store in a
different order must supply a name-preserving projection. For a component
`k`, read the child at `k.1` and parent at `k.2.value`. `Bound.compare`
passes the parent type and effective lookup collation to the scalar
comparison. It can return a partial result. Timing, actions, diagnostic IDs,
row identity and aggregate checks stay with the consumer.

## Recovering the logical key order

Import [ParentKey.Thms](ParentKey/Thms.lean) to use `Binding.bindWithKey?`
with the same arguments as `bind?`. It calls `bind?`, then recovers a
witness from the primary key or the existing candidate and eligibility
checks. This second search is opt-in. Existing ordered callers and
`ForeignKey.resolveParent` keep their original behavior.

On success, [KeyBinding](ParentKey/Defs.lean) contains the original
`pairs` and a complete logical `key` with its collations and directions.
**`order[i]` gives the FK declaration slot for key term `i`.**
Read the child column at `pairs[order[i]].1`. For key `(a,b,d)` and
`REFERENCES p(b,d,a)`, the slots are `[2,0,1]`. Distinct slots can
refer to the same child column.

For well-formed resolved child and parent tables, the following results
hold in the `Binding` namespace.

* `bindWithKey_erasure` projects the result back to `bind?`, including
  all refusals and the original declaration order.
* `bindWithKey_sound` gives `KeyBinding.Valid`. Its `witness` field for
  explicit targets gives candidate membership and `eligible`. Use
  `candidate_origin` to recover the primary key or the unconditional
  unique index evidence. The key positions are distinct. `permutation`
  covers every slot exactly once, `reconstruct` recovers every key
  position, and `ordered` gives the identity when the orders agree.
* `bindWithKey_implicit` gives the full primary terms, including any
  collation overrides, and the identity mapping. A different UNIQUE
  cannot fill in for a missing or wrong-arity primary key.
* `bindWithKey_scan` identifies the first matching folded name for
  each witness term. `bindWithKey_repeated_names` refuses duplicate
  explicit target names after folding.

**Physical consumers must prove the selected key and root for the
same table and image or refuse ambiguity.** The logical search enumerates
primary metadata first. SQLite walks its own index list. In the pinned
controls, with PK `(b,a)` and a created UNIQUE index on `(a,b)`,
explicit `REFERENCES p(b,a)` reads the created index. Omission reads the
primary index. Identical row diagnostics do not identify the root.

Repeated parent terms are outside the permutation proof. A created
UNIQUE index on `(a,a)` can shadow a valid `UNIQUE(a,b)` for an explicit
`REFERENCES p(a,b)`. SQLite loads the first child column twice and
accepts `(11,999)` against parent `(11,22)` in `foreign_key_check`.
The logical resolver can still return the distinct `(a,b)` witness.
`Table.WF` alone does not exclude this case. A physical ambiguity check
must consider repeated-term competitors even if they fail `eligible`.

From the repository root, run
[`tools/sqlite-foreign-key/check-parent-key.sh`](../../../../../../tools/sqlite-foreign-key/check-parent-key.sh).
It builds the [Lean examples](ParentKey/Examples.lean) and runs 38
[SQLite controls](../../../../../../tools/sqlite-foreign-key/parent_key.py)
with each FK build default. It requires a C compiler and Python 3.11+
linked dynamically to SQLite on Linux. An optional output path saves the
common JSON observations. The script verifies the source hash, source ID,
FK and trigger support, and runtime setting. It seeds in-memory databases
with checking off, enables it outside a transaction, and checks catalog
metadata, diagnostics and the lookup in
[`EXPLAIN PRAGMA foreign_key_check`](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146921-L146966).
These probes compare pinned observations with expected results. They
establish no general bytecode, storage or enforcement correspondence.

## Scope of the index scan proof

The pinned [sqlite3FkLocateIndex](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138049-L138116)
has three paths.

* Lines 138049–138062 accept a one-column rowid alias by omission or
  declared name. Lines 138070–138085 select a primary index in order for
  other implicit references. The adapter takes these cases from
  `primaryKey?`, including a clustered key without a separate index.
* Lines 138070–138071 require matching arity, uniqueness and no partial
  predicate. Lines 138093–138105 exclude expression terms and check
  effective against declared collations, with BINARY as the default.
* Lines 138107–138116 search the requested names for each index column.
  The resulting child mapping is in index order. The adapter keeps pairs
  in FK order. Including an indexed rowid PK twice in `candidates` does
  not affect the existence test.

`eligible_iff_scan` equates the adapter's permutation and collation test
with these arity, folded-name membership and collation conditions for a
single column-only candidate. It assumes a well-formed table, resolved
names and distinct **candidate** positions. It does not verify C execution
or the index chosen when multiple candidates qualify.

Distinct candidate positions matter. SQLite restarts the search at the
first requested name for every term. In 3.54.1 this control prepares
successfully, although the adapter rejects the repeated index terms.

```sql
PRAGMA foreign_keys=ON;
CREATE TABLE p(a,b);
CREATE UNIQUE INDEX k ON p(a,a);
CREATE TABLE c(x,y,FOREIGN KEY(x,y) REFERENCES p(a,b));
EXPLAIN INSERT INTO c VALUES(NULL,NULL);
```

## Collation control

With [SQLite 3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip),
run this in a fresh database with FK and trigger support. The implicit insert
succeeds. The last statement raises a foreign key mismatch. The same results
hold without the WITHOUT ROWID clause.

```sql
PRAGMA foreign_keys=ON;
CREATE TABLE p(k TEXT, PRIMARY KEY(k COLLATE NOCASE)) WITHOUT ROWID;
INSERT INTO p VALUES ('Ab');
CREATE TABLE c(x REFERENCES P);
INSERT INTO c VALUES ('aB');
PRAGMA foreign_key_check;
CREATE TABLE d(x REFERENCES P(K));
INSERT INTO d VALUES ('aB');
```

See `sqlite3FkLocateIndex` in [sqlite3.c](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
Implicit lookup keeps the effective PK terms. Explicit lookup checks every
candidate term against its declared collation before reordering into FK
order. Direction does not affect equality.

This profile assumes ordinary tables, NUL-free identifiers and valid schema
metadata. It does not certify that stored values, types or index contents
agree across representations. Failed lookup returns no binding. A diagnostic
scanner must distinguish a missing table from an ineligible key before
reporting violations. Parent scans and trigger comparisons require separate
justification, especially with primary-key collation overrides.
