# Composite FK satisfaction from one SQLite image

Import [CompositeForeignKeyImage.Thms](Thms.lean). The namespace is
`Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage`.
[Definitions](Defs.lean) · [Composite comparison results](../../../../Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Comparison.lean)

Obtain an immutable snapshot with [WholeImage.read](../../Integrity/WholeImage/README.md).
Preserve physical errors. On success call `inspect? snapshot`. The result
`none` declines the profile. On `some b`, `b.violations` lists the signed
child rowids lacking a parent, in table traversal order. **Only an admitted
image with an empty list passes.**

## Exact catalog

The parent text is `CREATE TABLE p(a INTEGER, b INTEGER, UNIQUE(a,b)) STRICT`.
The child text is one of the following two strings.

```sql
CREATE TABLE c(x INTEGER, y INTEGER, FOREIGN KEY(x,y) REFERENCES p(a,b)) STRICT
CREATE TABLE c(x INTEGER, y INTEGER, FOREIGN KEY(x,y) REFERENCES p(b,a)) STRICT
```

The third catalog row is the automatic UNIQUE index
`sqlite_autoindex_p_1`, owned by `p`, with NULL SQL. The three objects
must have distinct roots of the expected families. Each table record
must have a signed rowid and exactly two decoded INTEGER or NULL slots.
The existing local table checks allow duplicate NULL-bearing parent keys.

| Explicit target | Child-to-parent positions | Child values in physical (a,b) order |
| --- | --- | --- |
| p(a,b) | (0,0), (1,1) | x, y |
| p(b,a) | (0,1), (1,0) | y, x |

The physical index always contains `(a,b,rowid)`. Admission requires
strict traversal order and exact multiset equality with the entries
derived from the parent rows, including every rowid suffix. FK lookup
then needs one matching prefix, unless either child component is NULL.
An empty parent population admits only NULL-exempt children as satisfied.
A missing table falls outside catalog admission.

## Guarantees

| Theorem | Meaning |
| --- | --- |
| `Catalog.provenance`, `coverage`, `sources_injective`, `Bound.unique` | The complete catalog, selected order, both row populations and the index come from one parsed image. The automatic index contributes its NULL SQL. |
| `Catalog.positions`, `row_exact`, `Bound.populations` | The SQLite FK resolver returns the ordered named pairs. Every table cell supplies exactly one row with the same identity and field order. |
| `Bound.index_binding`, `index_iff`, `index_mismatch` | All physical index records, including interior entries, correspond to the full parent population. A missing or substituted entry precludes admission. |
| `Bound.satisfied_iff`, `any_null` | The abstract row predicate is equivalent to either NULL component or one complete entry with the appropriately ordered pair and some rowid suffix. |
| `Bound.violation_iff`, `pass_iff`, `diagnostics_eq`, `scalar_count` | The checker identifies exactly the violating occurrences. Its result agrees with the existing diagnostics at FK ID 0 and the checked scalar recount. |

The existing composite fixture carries two alternative FKs. This consumer
uses its checked rows and selects **one** relation from the child CREATE.
It makes no whole-fixture `Snapshot.ForeignKeysValid` claim. The generic
[ordered catalog resolver](../../../../Semantics/SQLite/Relational/Catalog/Defs.lean)
declines a permuted target. Here `Composite.resolved` uses the
[SQLite FK resolver](../../../../Semantics/SQLite/Relational/ForeignKey/Defs.lean)
with an eligible table UNIQUE key.

## Verification and limits

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Thms
bash tools/sqlite-foreign-key/check-composite-image.sh
```

The [oracle](../../../../../tools/sqlite-foreign-key/composite_image.py)
uses hash-pinned SQLite 3.54.1 with both FK build defaults. It disables
enforcement to seed violations and inspects reloaded in-memory copies
with enforcement enabled. It compares the two PRAGMAs for FK metadata
and diagnostics, index metadata, sources, roots, ordered table and index
contents, and the violation count. Only diagnostic order is normalized.

Per build, seven admitted images cover asymmetric swaps, split witnesses,
partial NULLs, duplicate occurrences, signed extremes, empty parents
and an index with interior records. Four catalog controls are refused.
Two additional controls substitute a sorted, equal-sized index leaf
in memory. A changed rowid suffix alone leaves SQLite's FK check empty
but fails integrity checking and this consumer's admission.

The pinned [index selection](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138062-L138119)
maps requested names to physical index positions. The
[diagnostic path](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146921-L146966)
tests for NULL and probes the key prefix. These observations are finite
evidence. Proofs are relative to the shared reader and two exact SQL
spellings. The caller must exclude sidecars and concurrent changes.
No general DDL, mixed comparison, enforcement, post-error behavior,
storage writes or bytecode correspondence is covered.
