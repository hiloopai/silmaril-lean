# Binding a clustered STRICT table

[Clustered.bind](Defs.lean) consumes an existing
[WholeImage snapshot](../../Integrity/WholeImage/Defs.lean). It has no
caller in the existing resolver, report, VACUUM or CLI. The only
declaration shape is

```sql
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID
```

Identifiers can vary. The table name must be ordinary and the column
names distinct under SQLite name folding. Quoted fields supply candidate
names. The entire five-field catalog record must equal the regenerated
record, including both owner fields, signed root and exact SQL. The
resolved primary key supplies the names in the SQL and the physical
slots. No PRAGMA, interpretation or column map is supplied by the caller.

## Contract

1. **Binding.** The forest must contain exactly one object.
   [Names.wf, Names.layout and Binding.catalog](Thms.lean) tie the
   [resolved table][model] and its clustered key to the sole page-1
   cell and index-family assembly. The same snapshot carries ownership
   and conditional pointer-map agreement. As in [SQLite's conversion][pk],
   the primary tree is the table root. There is no second catalog
   entry for it. Binding needs no logical verdict.
2. **Projection.** [PrimaryIndex.Projection][projection] takes primary
   positions [2,0] then the remaining position [1]. Row.reconstruction
   gives both directions and the key tuple. Binding.rows_iff and row_iff
   cover each ordered Wire entry in the same assembly, including
   interior records. A decoding, width, key-type or payload-type
   mismatch gives none for the whole projection. The binding and raw
   entries remain available. Keys must be two non-NULL signed integers.
   The non-key INT can also hold NULL.
3. **Key checks.** OrderedKeys is nondecreasing order. UniqueKeys
   excludes duplicate keys anywhere in the list. Their conjunction
   is equivalent to strict order. Row.key_lt and Row.key_eq use the
   shared integer comparator on (b,a) alone. These decidable predicates
   are independent of binding and projection. They supply facts for
   a future report consumer. They do not produce SQLite diagnostics.

The guarantees depend on the shared reader and record decoder. The
declared schema is an exact rendering for this shape. Other spellings,
keys, secondary indexes, PK autoindex entries and additional objects
remain unsupported. No broader DDL equivalence, full integrity verdict,
candidate generation, preservation or publication follows.

## Regression

[Run the disposable tests][tests] in a checkout with the pinned Lean
toolchain, Lake dependencies, Python 3 and GCC.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$src" "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.Clustered.Thms +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms
python3 -I tests/formats/sqlite-clustered/check.py "$tmp/sqlite3"
```

The driver pins SQLite 3.54.1 and three image hashes. Stock
VACUUM preserves the records at root 2 in NONE mode and moves
them to root 3 in INCREMENTAL. The existing Resolved.bind continues
to refuse the declaration. A renamed column, a nullable tail and
both signed limits exercise the projection.

| Leaf edit | OrderedKeys | UniqueKeys |
|---|---|---|
| Reverse two pointers, preserve the record multiset | false | true |
| Equal keys with different tails | true | false |
| Separate the duplicate keys by a larger key | false | false |

All three bind and project. Stock quick check returns ok and
[full check][check] reports a primary-key order error for each.
A NULL primary term still binds but fails projection. Both stock
checks report the NULL. Changes to the declared key, type, owner,
root family or object count are refused. An out-of-file root fails
the physical read. These fixtures exercise leaf records only.

[model]: ../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean
[pk]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L129195-L129217
[check]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147203-L147220
[projection]: ../../Integrity/WithoutRowid/PrimaryIndex/Defs.lean#L382-L402
[tests]: ../../../../../tests/formats/sqlite-clustered/check.py
