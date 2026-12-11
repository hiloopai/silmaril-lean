# Primary keys in WITHOUT ROWID secondary records

Import [`Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Thms`](Thms.lean).
The namespace is
`Silmaril.SQLite.Relational.Resolved.SecondaryLocator`.
[API](Defs.lean) · [Recovery proof](../../../../../Proofs/Semantics/SQLite/Relational/Schema/SecondaryLocator/Recovery.lean) ·
[Controls](../../../../../Formats/Sqlite/Schema/SecondaryLocator/Checks.lean)

## Plan and guarantee

```lean
plan? (t : Table L) (i : Fin t.created.length) : Option (Plan t i)
```

The position indexes the owner's explicit CREATE INDEX list. Both UNIQUE and
nonunique indexes work. The plan requires a WITHOUT ROWID primary key,
no predicate, column terms only and distinct primary (position, folded
collation) pairs. Supply resolved, effective metadata for the current
revision. Use decoded, NUL-free collation names. Table and schema
well-formedness are separate obligations.

For `p : Plan t i`, `p.key` is the exact declared key, including repeated
terms. `p.fields` appends `p.aux` in primary order. A PK term is omitted
from that suffix precisely when a declared term has its position and
ASCII-folded collation. Direction does not affect reuse. Appended terms
retain PK direction. The logical PK always uses `p.primary`'s metadata.

```lean
theorem Plan.recover_pk (p : Plan t i) {α : Type} (row : Fin t.width → α) :
    p.gather? (p.fields.map fun k => row k.value) =
      some (p.primary.columns.map fun k => row k.value)
```

| API | Contract |
|---|---|
| `plan?_iff`, `Plan.selected` | A plan exists exactly on success. Every witness for that owner and position is the selected plan. |
| `Plan.primary_spec`, `key_spec`, `aux_spec` | Agreement with `t.primaryKey?`, the explicit terms and the ordered subsequence of missing PK terms. Metadata is preserved. |
| `Plan.slot`, `slot_matches`, `slot_in_key`, `slot_injective` | Each PK ordinal selects a distinct bounded record slot with matching identity. Reuse selects the first match. It is in the declared prefix exactly when that prefix covers the term. |
| `Plan.gather?`, `gather?_none`, `recover_pk` | Reject either width mismatch. Given a projection of one row, recover the whole PK in order, even with no suffix. |

## Use by Integrity or VACUUM

1. Bind the owner, explicit index, catalog root and decoded records on the same
   image. Independently check all field ordinals, positions, effective
   collations, directions and key flags against `p.fields`. The declared
   prefix length is `p.key.columns.length`.
2. Call `p.gather? valuesPhysical`. The zero-based slot vector for a
   consumer that caches positions is `List.ofFn fun j => (p.slot j).val`.
   Keep the width check when using that vector.
3. Compare the result with the primary tree's tuple in PK order. Establish
   correspondence to the row projection before applying `recover_pk`.
   Check multiplicity, NULL restrictions, value decoding, comparators and
   traversal order separately. Rebind on an output image after a rebuild.

A same-width forged record can yield a tuple. Repeated fields could even
disagree. The theorem concerns value-level projections of a single row.
It gives no byte-level, SQL, comparison, membership, uniqueness, integrity
or rebuild verdict. The module has no reader dependency. No runtime or
admission path calls it.

## Pinned comparison

SQLite 3.54.1, [source pin](../../../../../../corpus/sqlite/releases.toml).
See [sqlite3.c](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
lines 129134–129157 (`isDupColumn`), 129283–129298 (PK normalization)
and 131134–131156 (explicit secondary
creation). The UNIQUE constraint conversion at 129313–129344 has separate
descending-key behavior. Automatic indexes are outside the input type.
Selecting the first matching field is a deterministic model choice.
Recovery does not require SQLite to select the same occurrence.

The fixture uses declared columns (a, v, b) and PK (b DESC, a NOCASE ASC).
Slot numbers below are in logical PK order.

| Explicit key | Auxiliary terms | Slots |
|---|---|---|
| v, a nocase DESC | b DESC | 2, 1 |
| v, a BINARY DESC | b DESC, a NOCASE ASC | 2, 3 |
| a DESC, b ASC (UNIQUE) | none | 1, 0 |
| v | b DESC, a NOCASE ASC | 1, 2 |
| v, b ASC, b DESC | a NOCASE ASC | 1, 3 |

Kernel examples check the owner, plans, wrong widths and refusals. Evaluated
regressions compare every field with independent stock shell output, then
read all six roots with the existing `PrimaryIndex.scan?`. They check the
ordered primary stream, each complete secondary stream and each recovered
tuple against fixture rows in independently specified traversal orders.
The declarations and roots are test inputs. The tests cover 19 metadata
rows, five primary records and 25 secondary records, all on leaf pages.
Among rows with NULL `v`, BINARY DESC puts `ace` first and NOCASE DESC
puts it last. Two rows tie on `b` so the order of the appended `a` also
matters.

From the repository root, regenerate the database and metadata, compare
both byte for byte, and repeat the metadata query on a read-only reopen.
The SHA-256 of `locator.db` is
`5819ce17f74c742184b7983c38fa4e70cda9c6d6efb0daa52f94d253eac55435`.

```sh
set -eu
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
f=Silmaril/Formats/Sqlite/Schema/SecondaryLocator/data
d=$(mktemp -d)
cc "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
"$d/sqlite3" "$d/locator.db" < "$f/locator.sql" > "$d/xinfo.txt"
cmp "$f/locator.db" "$d/locator.db"
cmp "$f/xinfo.txt" "$d/xinfo.txt"
sed -n '/^\.mode list/,$p' "$f/locator.sql" | "$d/sqlite3" -bail -readonly "$d/locator.db" > "$d/reopen"
cmp "$f/xinfo.txt" "$d/reopen"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.SecondaryLocator.Checks
lake env lean -DwarningAsError=true "$f/../Checks.lean"
```
