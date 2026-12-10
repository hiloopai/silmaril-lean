# SQLite schema capabilities and secondary index metadata

The [resolved model](../../../../Semantics/SQLite/Relational/Schema/Resolved/README.md)
describes objects in one database at one revision. Its structural proofs
are independent of any parser, file geometry or evaluator. The following
matrix compares the model with three **different** operations on it.

- [D2 projection](../../../../Semantics/SQLite/Relational/Schema/Projection/README.md)
  maps one resolved table into the existing relational table catalog.
- [Packed reader](../LeafCatalog/README.md) admits a complete database.
  Its separate `bind?` consumes a canonical parsed table row independently
  of page size, without certifying the rest of the catalog.
- [Index metadata](Defs.lean) resolves **one** secondary index against
  supplied owner columns and layout. It consumes SQLite observations.
  It neither parses CREATE INDEX nor admits any database file.

## Capability matrix against SQLite 3.54.1

Each column lists support within that operation's profile. A dash means
the operation does not implement that feature.

| SQLite object or distinction | Resolved representation / structural check | D2 projection | Packed file admission | Index metadata |
|---|---|---|---|---|
| Ordinary dynamic / STRICT | Mode-indexed types, ordinary affinity, declared collation and NOT NULL | Both | STRICT only | Either owner mode. No inference of types. |
| Hidden rowid, INTEGER alias, indexed PK, AUTOINCREMENT | Separate layouts and allocation. Alias requires a supplied INTEGER. | Layout and PK positions. Allocation omitted. | Hidden rowid or ordinary alias | Requires rowid layout. Verifies the auxiliary rowid term. |
| WITHOUT ROWID | Nonempty ordered PK on supplied columns. Table entry has an index root. | PK positions and organization | — | Refused. Auxiliary PK columns need separate rules. |
| DEFAULT, CHECK, VIRTUAL / STORED | Distinct sources, storage and local reads. Rankings exclude cycles in reported reads. | CHECK and direct generation only | Supplied columns only | Owner positions only. No expression resolution. |
| Persistent PK and UNIQUE autoindexes | Origin, slot, nonempty ordered column key, NULL catalog SQL | Constraint positions with matching declared collation | — | UNIQUE origin only, exact owner/slot spelling and SQL NULL |
| Explicit unique / nonunique index | Ordered column or expression terms, optional predicate, effective collation and direction | — | — | Full column-only keys, including collation overrides, ASC/DESC and repeated terms |
| Partial / expression index | Predicate and expression syntax supplied by `Language` | — | — | Refused. PRAGMAs signal partial or expression but omit the expression AST. |
| View and output | Query, declared/inferred output, checked arity and names. SQLite has no generated-view storage class. | — | — | — |
| Trigger | Table/view target, timing, event-specific OLD/NEW, guard, nonempty body | — | — | — |
| Virtual / shadow table | Module arguments, optional visible/hidden columns, shadow owner | Table data only, no role | — | No module or ownership evidence |
| Catalog and internal objects | Entry type, expected root family, SQL presence, internal names and namespaces | Table metadata only | Canonical ordinary tables only | Original five fields of the index row, including root and nullable SQL |
| Foreign keys | Existing D2 declarations and separate FK binding | Caller-supplied list | — | No parent matching, timing or actions |

Executable comparison, expression evaluation, index contents, schema
evolution and extension callbacks require separate evidence. A named
collation can remain opaque. The packed reader additionally requires its
512-byte rollback profile and exact DDL dialect. Neither restriction is
a limit on the inductive model or on index metadata resolution.

## Resolve one index

Import [Thms](Thms.lean). The namespace is
`Silmaril.Formats.Sqlite.Schema.IndexMetadata`.

```lean
resolve? (t : Table L) (obs : Observation) : Option (Binding t obs)
```

Use one consistent SQLite snapshot and a resolved owner `t`. Keep `obs`
regardless of success. Supply the following decoded fields in order.

| Input | Fields |
|---|---|
| `catalog` | The five [sqlite_schema](https://sqlite.org/schematab.html) fields, with SQL as TEXT or NULL |
| `summary` | Queried table, [index_list](https://sqlite.org/pragma.html#pragma_index_list) name, unique, origin, partial. Omit the enumeration counter. |
| `terms` | Queried index, [index_xinfo](https://sqlite.org/pragma.html#pragma_index_xinfo) seqno, cid, name, desc, coll, key. Include every row in seqno order. |

The resolver constructs a positional key and a `Resolved.Index`. It accepts
only an exact match between `describe` and the entire observation. Table,
index and column spellings must match exactly. The final auxiliary field
must be the ascending BINARY rowid with cid −1 and NULL name. It stays
outside the declared key. A custom collation name needs no implementation
for this metadata check.

- `Binding.faithful`, `catalog`, `summary` and `xinfo` recover every
  supplied field, including the locator and sequence numbers.
- `Binding.declaration` relates `b.index` to the existing
  `Table.indexDecl` with exactly those ordered named column terms,
  collations, directions, uniqueness and no predicate.
- `Binding.sqlNull_iff` identifies the constraint origin within this
  profile. `reject_partial` and `reject_clustered` prove refusal.

## Trust boundary and open cases

**The PRAGMA results are inputs.** For origin c the SQL is opaque and
copied verbatim. For origin u, the spelling alone is insufficient.
The summary must report UNIQUE origin and the catalog must have NULL SQL.
The proofs establish fidelity to the supplied metadata. They cannot
authenticate its source, prove that SQL generates it, or certify the owner
declaration. Invented or stale PRAGMA results can disagree with the SQL.
Obtain fresh observations after DDL, and retain the original catalog records.

A result is one binding. It does not modify the owner, claim completeness
of its index list, establish namespace freshness or root ownership, or
validate any index tree. Do not drop failed resolutions when assembling
a schema. Origin pk, cid −2, partial predicates, missing or nonstandard
locators and mismatched fields have no binding. Planner-created transient
indexes have no persistent catalog row. A larger adapter needs a shared
DDL AST for expressions and predicates, PK suffix rules for clustered
tables, and reconciliation of all catalog objects before attachment.

## Pinned fixture

[Checks](Checks.lean) uses the [existing rowid cursor](../../BTree/Rowid/Defs.lean)
and record reader on a 1024-byte-page file. The [SQL script](data/indexes.sql)
freezes stock PRAGMA outputs in test tables. It also prints the catalog and
runs integrity_check. The fixture parser resolves the STRICT events owner
through `LeafCatalog.bind?`. The tests supply legacy and clustered owner
columns/layout explicitly. They do not infer those declarations from SQL.

[Source pin](../../../../../corpus/sqlite/releases.toml) 3540100.
See sqlite3.c lines 146691–146758 for PRAGMA emission. SHA-256 of
`data/indexes.db` is
`cda617508148cc1170ce1b80b72690e2c8baabc1aa792ac4d1850c8604d3127a`.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Schema.IndexMetadata.Checks
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
p=Silmaril/Formats/Sqlite/Schema/IndexMetadata/data
d=$(mktemp -d)
cc -DSQLITE_ENABLE_FTS5 "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
"$d/sqlite3" "$d/indexes.db" < "$p/indexes.sql"
cmp "$p/indexes.db" "$d/indexes.db"
```
