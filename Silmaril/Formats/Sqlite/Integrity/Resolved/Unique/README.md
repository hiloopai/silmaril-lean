# Bind one declared UNIQUE autoindex to a SQLite snapshot

`Silmaril.Formats.Sqlite.Integrity.Resolved.Unique` is an opt-in catalog
adapter. Import [Defs](Defs.lean) for execution or [Thms](Thms.lean) for
theorems. **Binding success gives no integrity verdict.** The existing
[resolver](../README.md) and [whole-image reports](../../WholeImage/README.md)
still decline NULL-SQL declarations.

## Inputs and outputs

Call `Unique.bind s` with the [snapshot](../../WholeImage/Defs.lean) from
`WholeImage.read file limits`. If the catalog also contains an explicit
index, call `Unique.bind s (some obs)` with its
[metadata](../../../Schema/IndexMetadata/Defs.lean). Supply no metadata
for the automatic index. The result is `Except Refusal (Binding s obs)`,
where the parameter of `Binding` is the optional observation.

| On success | Meaning |
|---|---|
| `b.decl.row` | Original table record, including its full SQL and root |
| `b.decl.table` | STRICT column layout with the single declared UNIQUE key |
| `b.automatic` | Derived `IndexDef` paired with the original automatic index assembly |
| `b.observation` | Derived catalog, summary and ordered key terms with the trailing rowid locator |
| `b.extra.explicit?` | Optional, separately checked descriptor and assembly |
| `b.slots.covers` | Exact original forest, with the owner first and both possible orders of the index records |

The pairs have no assigned report order. Rebind each image against its
own snapshot. The [physical reader](../../WholeImage/README.md) requires
closed, stable bytes and retains its existing ownership, layout and
resource checks. The adapter does not reread trees or check entry
populations. A short index, stale keys or non-unique entries can bind.

## Exact spelling

For example, the following owner generates `sqlite_autoindex_t_1`
with key positions `[2, 1]` and an implicit rowid locator.

```sql
CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "v" INT, "w" INTEGER, UNIQUE("w", "v")) STRICT
```

The [column codec](../../../File/LeafCatalog/Defs.lean) and
[table binder](../../../Schema/LeafCatalog/Defs.lean) check an intermediate
row containing the columns without the UNIQUE clause. `parse?` resolves
the quoted terms against those distinct column names. Success requires
the complete reconstructed row, including the trailing constraint, to
equal the original row. The intermediate `decl.base.row` alone is
insufficient. The constraint key is nonempty, with distinct nullable
INT or INTEGER columns, BINARY collation and ascending direction.
A conventional INTEGER PRIMARY KEY alias is optional and cannot be
a key term.

The [SQLite 3.54.1 parser](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L184798-L184816)
uses `OE_Default` for the omitted conflict clause. Uniqueness checks
[default to ABORT](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L141815-L141824)
without an override. With no prior index on this table the
[generated ordinal](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L130959-L130966)
is one. The [schema loader](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148598-L148621)
assigns a root to an index already created by the owner declaration.
The bridge requires the exact five-field record including SQL NULL.
Empty text, a different owner or a different spelling fails.

An explicit companion must pass the existing `Resolved.Canonical`
and metadata checks against the owner's columns and its own original
cell and root. Its stored SQL must regenerate exactly as quoted
`CREATE [UNIQUE] INDEX`. The same nullable key restrictions apply.
The resolved table view contains the constraint alone.

Other catalogs are outside this profile. Refusals cover extra, missing
or ambiguous objects, indexed PKs, WITHOUT ROWID, repeated or coalesced
constraints, column-level UNIQUE, explicit conflict clauses (including
ABORT and REPLACE), direction or collation clauses, expressions and
partial indexes. A failure to obtain a physical snapshot precedes
these declaration checks.

## Guarantees

- `Binding.owner_source` and `derived` recover the full owner and
  declaration from the first original cell alone. `Declaration.descriptor`
  identifies the unique constraint, zero-based slot and ordered positions.
- `Binding.sole_null` identifies exactly one original cell and tree.
  `catalog` gives the five fields and `attached` identifies the same
  parsed file, successful assembly, claim root and membership in the
  snapshot's tree claims. `unique_pair` gives identical automatic
  descriptors and assemblies across bindings of the same snapshot.
- `Binding.projected` preserves the descriptor, claim and positional
  key decoding **if** a later `WholeImage.indexData?` succeeds.
  `Companion.projection` gives the original explicit record, canonical
  metadata and assembled root.

These statements are relative to the shared executable readers and
the narrow renderer. They establish neither a general SQL parser
correctness theorem nor SQLite diagnostic parity.

## Checks

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Thms sqlite-resolved-regression
python3 -I tests/formats/sqlite-resolved/check.py
make check CHECK_TARGETS='sqlite-resolved-regression +Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Thms +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms sqlite-reports-regression sqlite_vacuum_lean'
```

The [tests](../../../../../../tests/formats/sqlite-resolved/check.py)
check the [fixture hashes](../../../../../../tests/formats/sqlite-resolved/fixtures.sha256)
and the pinned [SQLite source ID](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
Nine bindings reproduce SQLite's automatic metadata, including the
locator, without passing it into the bridge. Changing the UNIQUE
column leaves the NULL record and every data page identical. The
derived position changes and SQLite reports two missing entries.
Additional fixtures exercise count errors, equal-count duplicates,
nullable keys, a composite key, either catalog order, mapped roots and
stale explicit metadata. The 108 bounded/default and large-limit
reports are SQLite observations only. There are 31 refusal checks.
