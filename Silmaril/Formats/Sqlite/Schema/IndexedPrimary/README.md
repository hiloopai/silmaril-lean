# Content of a separately indexed rowid primary key

Import [IndexedPrimary.Thms](Thms.lean).
[Definitions](Defs.lean) · [Proofs](../../../../Proofs/Formats/Sqlite/Schema/IndexedPrimary.lean)

## From roles to contents

Given a [PrimaryRoles.Binding](../PrimaryRoles/README.md) b for resolution r,
use `inspect b` to retain the decoded evidence or `check b` for a Boolean
result. Both consume the existing owner and companion assemblies.

| Result of check | Meaning |
|---|---|
| `.error .noCompanion` | No separately indexed rowid primary |
| `.error .keyType` | A primary column is outside STRICT INT/INTEGER |
| `.error .ownerRecord`, `.ownerShape`, `.projection` | Owner decoding, rowid/width or key projection stopped |
| `.error .indexRecord` | Index decoding, width, scalar class or non-NULL locator check stopped |
| `.ok false` | Decoding succeeded but at least one content obligation failed |
| `.ok true` | All four obligations below hold for this owner |

The exact decision theorem is

```lean
check b = .ok true ↔
  ∃ x, inspect b = .ok x ∧ Valid (directions r.key) x.expected x.actual
```

The returned `Decoded b` retains the companion identity, key-type check
and every decoding equation. `x.indexed` identifies the indexed layout.
[WholeImage.tableCells?](../../Integrity/WholeImage/Defs.lean) drops table
separators. Require a rowid and exactly the declared column width.
[Integrity.expectedEntry](../../Integrity/Index/Defs.lean) projects the
resolved positions in term order and appends the signed rowid.
[WholeImage.indexKey?](../../Integrity/WholeImage/Report.lean) decodes every
wire index record, including interior entries. `x.projection` and
`x.traversal` give the two position-preserving relations. Failure of
any projection stops inspection. Neither sequence is sorted or filtered.

## Four independent obligations

1. `Valid.covers` requires a permutation of complete projected records,
   including multiplicity and the signed rowid suffix.
2. `Valid.nonnull` excludes NULL throughout each expected key.
   A NULL primary term decoded from both trees fails this obligation.
3. `Valid.unique` drops the last field and requires distinct declared
   prefixes. Different locators cannot make a repeated prefix unique.
4. `Valid.ordered` gives strict pairwise order of the complete actual
   records in traversal order. `agrees_iff` justifies adjacent comparisons.

The existing `IndexDef` does not encode DESC. `decoderSpec` supplies
positions for projection and width for decoding only. The ASC-only
`indexData?` and `WholeImage.Corresponds` cannot express mixed directions.
Use the same `Integrity.Key` lexicographic order on comparison keys.
`orient_lt` proves integer order reversal for DESC via negation in
unbounded Int. `orderKey_suffix` proves that only the declared terms
transform. The final signed rowid stays ascending. Compare for
correspondence and uniqueness using the original values.

Use these laws with `v : Valid (directions r.key) x.expected x.actual`.

| Law | Consequence |
|---|---|
| `x.record_owner v he` | Each bound wire entry decodes to the complete projection of exactly one owner row |
| `x.for_owner v ht` | The row has a full-width key, `uniqueKey` returns it, and the key plus signed rowid occurs exactly once |
| `x.unique_keys v` | Owner keys before appending rowids are distinct |
| `x.counts v` | Wire index record count equals owner row count |

The comparison proof covers non-NULL BINARY integers. There is no
general NULL sort policy, collation or storage-class comparator here.
The result concerns decoded values. It does not establish canonical byte
encodings, validate non-key values or cover the binding's remaining
catalog objects. The executable permutation and uniqueness checks can
take quadratic time. This is an opt-in specification with no integrity
verdict, scheduling, SQL routing, writer or admission effect.

## Pinned controls

The [SQLite 3.54.1 source](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
imposes NOT NULL on non-alias STRICT primary columns (129566–129572),
sets term collations and directions and appends the rowid (131126–131158),
and passes only nKeyCol to OP_NoConflict (141861–141864).

The [stock driver](../../../../../tests/formats/sqlite-indexed-primary/check.py)
reuses the role fixtures and SQLite source-ID check. For columns a, b
and `PRIMARY KEY ("B" DESC,"a" ASC)`, index_xinfo reports positions
1 DESC, 0 ASC, −1 ASC. Only the first two are key fields. Both NULL
inserts and a repeated prefix under a different rowid fail. A non-STRICT
control permits repeated NULL-bearing prefixes and exposes signed
ascending locators −5 and 42. It is outside the checked profile.

The [Lean driver](../../../../../tests/formats/sqlite-indexed-primary/Check.lean)
exercises both signed 64-bit extremes, ties on b, a 120-row traversal
with interior index records and a catalog with unrelated objects.
Every edited image below still binds.

| Edit | Discriminator |
|---|---|
| Empty companion | One projected owner entry, zero actual entries |
| Change (9,73,1) to (9,74,1) | Counts, rowid and order agree, full records differ |
| Swap cell pointers | Same multiset, wrong order |
| Repeat (9,73) in both trees with rowids −3 and 4 | Ordered and covered, prefix uniqueness fails |
| Replace a with NULL in both trees | Covered, STRICT non-NULL rule fails |
| NULL rowid suffix | Index record stop |

The test also proves that no actual sequence can validate a repeated
expected prefix or a NULL primary term.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.IndexedPrimary.Thms +SqliteCreate.Session.ImmutableSchema
python3 -I tests/formats/sqlite-inline-primary/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-primary-declaration/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-indexed-primary/check.py "$tmp/sqlite3"
```
