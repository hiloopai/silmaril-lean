# Foreign keys in SQLite 3.54.1

The library distinguishes three questions.

| Question | Interface | Checked result |
| --- | --- | --- |
| Is there a usable declaration? | `WellFormed`, `SchemaValid`, `resolve` | `resolve_iff`, `absent_not_wellFormed` |
| Which child rows lack a parent? | `Relation.Satisfied`, `violations`, `diagnostics` | `count_zero_iff`, `diagnostics_empty_iff`, `diagnostics_missing_iff` |
| Can this edit or transaction finish? | `Enforced`, `Connection.statement`, `Connection.commit` | `statement_tracks`, `writes_commit_valid` under explicit tracking hypotheses |

## Relational contract

[Silmaril.Relational.ForeignKey](../../Silmaril/Semantics/Relational/ForeignKey/Thms.lean)
uses a finite list of edges over any database type. Each edge projects two lists
of row occurrences and supplies paired key components and a directional
comparison. Both projections may read the same table. A NULL in **any** child
component suffices (MATCH SIMPLE). Otherwise **one** parent row must have a
non-NULL match in every position. A missing parent can be projected to the
empty list for this row test. The test alone cannot certify the schema.

`total_zero_iff` characterizes satisfaction of all edges by a zero count.
`Relation.count_cons_child` counts a newly unmatched child once.
`Relation.count_cons_parent` subtracts precisely the previously unmatched
children repaired by the insertion. Read these equations backwards for deletion
and compose them for updates. `repairs_eq_references` gives the parent scan
count when no other parent witnesses a referencing child. Applying it to an
index requires uniqueness **and** coherent key and lookup comparisons.

## Catalog and scalar adapter

[Silmaril.SQLite.Relational.ForeignKey](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Thms.lean)
reads the existing schema and catalog. `explicit` wraps a catalog FK.
`Declaration` also permits an omitted parent list and carries timing and
actions. `SchemaValid` checks the catalog's explicit declarations. Use
`WellFormed` separately for additional declarations. Use `edge` with the
output of `resolve` and typed projections. The caller must enumerate all
relevant edges and supply the complete candidate index list for negative tests.

* Omission selects the whole primary key in declaration order. An explicit
  list may permute one entire PRIMARY KEY or UNIQUE key. A separate index
  must be unique, unconditional, use named columns and inherit or match each
  declared collation. Distinct parent positions and equal arity prevent
  truncation when pairing columns. Use normalized names in one database.
* Only declared columns are eligible. A named INTEGER PRIMARY KEY alias is
  eligible. A hidden rowid spelling is not a column. A declared column
  shadowing that spelling still needs a qualifying key. The schema supplies
  alias status, including the distinction from INT PRIMARY KEY, the inline
  INTEGER PRIMARY KEY DESC exception and WITHOUT ROWID.
* `null_no_conflict` permits duplicate NULL-bearing UNIQUE keys at the key
  comparison layer. Separate NOT NULL and primary-key rules still apply.
  External index contents and their uniqueness are caller obligations.
* `catalog_holds_iff` gives the exact correspondence on the existing
  catalog checker's narrower, ordered resolution domain. `diagnostics`
  returns one (table, rowid or NULL, parent, FK id) per violation. A missing
  table yields only non-exempt rows. An ineligible key in a present table
  yields a mismatch, even with no rows. Relevant enforced DML can fail during
  preparation even for a NULL input. Neither `integrity_check` nor
  `quick_check` checks foreign keys.
* [Scalar.lean](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Scalar.lean)
  applies the parent's affinity to the stored child and compares using the
  parent's collation. It reuses `Affinity.apply` and `SelectWhere.checkedEqual`
  and adds ASCII NOCASE and space-only RTRIM. `active_comparison` and
  `checkedCount_zero_iff` relate the partial lookup to a supplied total
  catalog callback. Unsupported active comparisons or disagreement yield
  `none`. The generic `diagnostics` trusts the callback.

### Declared NOCASE parent and RTRIM child

The read-only [TextNoCase profile](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/TextNoCase/Defs.lean)
models the stored rows and normalized declarations of these two tables.

```sql
CREATE TABLE p(k TEXT COLLATE NOCASE UNIQUE) STRICT;
CREATE TABLE c(x TEXT COLLATE RTRIM REFERENCES p(k)) STRICT;
```

The [theorems](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/TextNoCase/Thms.lean)
separate three questions.

* **Eligibility.** `resolved`, `sole_key` and `wellFormed` show that
  both resolvers pair `x` with `k` and that the only logical candidate
  is the inherited table UNIQUE key. Replacing it with a BINARY-only
  index causes a schema mismatch even for a NULL child.
* **Comparison.** `Store.admitted` checks every key on both sides for
  NULL or valid NUL-free UTF-8 text. `parent_text_affinity` preserves
  stored text. `scalar_text_nocase` derives equality after folding only
  ASCII A–Z from `compareChild`. `parent_conflict_iff` gives the same
  criterion for non-NULL UNIQUE conflicts. `text_nocase_agrees` proves
  agreement with the catalog callback from the byte checks alone.
* **Satisfaction.** `text_nocase_holds_iff` equates catalog validity
  with every child being NULL or having a non-NULL parent with equal
  folded bytes. `violation_iff`, `checked_zero_iff` and
  `empty_diagnostics_iff` characterize failing rows, zero checked
  violations and empty diagnostics for this same population.

Run `bash tools/sqlite-foreign-key/check.sh` from the project root.
The [examples](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/TextNoCase/Examples.lean)
and [SQLite probes](check.py) cover duplicate NULLs, case changes,
trailing spaces, non-ASCII letters and repeated violating children.
For parent `Ab`, child `aB` matches but `Ab ` fails despite RTRIM.
See the pinned [key eligibility](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138070-L138127),
[diagnostic lookup](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146898-L146963)
and [NOCASE comparator](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L189459-L189481).

The proof assumes stock built-in collations. Mixed storage classes,
embedded NUL, malformed or non-UTF-8 text, omitted targets, collation
overrides and competing indexes are excluded. SQLite can accept inputs
outside this domain. The profile gives no parser, file provenance,
physical index selection, enforcement or bytecode correspondence.

### STRICT ANY child referencing the same TEXT key

[AnyToText](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/AnyToText/Defs.lean)
keeps the parent, explicit target and comparison callbacks above.
The child is `c(x ANY COLLATE RTRIM REFERENCES p(k)) STRICT`.
Its stored integers remain integers. The parent's TEXT affinity
converts an integer **for lookup**. Stored text retains its spelling.

The [proof](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/AnyToText/Thms.lean)
covers every signed 64-bit integer from −2⁶³ through 2⁶³−1.
`integer_affinity`, `magnitude_digits` and `rendered_bytes` connect
the existing scalar rendering to an optional minus sign and 1–19
unpadded ASCII decimal digits. The magnitude is computed after
conversion to unbounded `Int`. The digits recover that magnitude.
`rendered_supported` proves byte validity without a rendering premise.

* `scalar_integer_text` proves that a matching parent's **raw bytes**
  equal the signed decimal bytes. NOCASE cannot fold a letter into
  a digit or a minus sign. Text children still use ASCII-folded
  equality. NULL children are exempt and NULL parents supply no witness.
* `Store.admitted` checks both populations, allowing integers only on
  the child side. `agrees`, `row_iff` and `any_to_text_holds_iff`
  derive comparator agreement and catalog satisfaction from that domain.
* `violations_eq`, `checked_count` and `diagnostics_eq` preserve
  every failing occurrence and its rowid. Zero count and empty
  diagnostics are each equivalent to catalog satisfaction.

The same [test runner](check.sh) compares nine populations per FK
build default, including both signed endpoints. For integer `7`
and parent text `'7'`, the FK is satisfied even though both
`p.k = c.x` and `c.x = p.k` are false. Parent `'007'` matches
child text `'007'` and fails to match integer `7`. The probes check
the stored class and decimal spelling separately from FK diagnostics.

See the pinned [lookup copy](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138237-L138275),
[TEXT affinity](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L96688-L96701),
[integer rendering](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L37923-L37958)
and [ordinary comparison affinity](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L113216-L113233).
The C renderer handles the signed minimum with unsigned magnitude 2⁶³.
The universal result is about Lean's scalar semantics. SQLite agreement
is tested on the pinned cases. REAL, BLOB, unsupported text encodings
and the metadata and execution exclusions above remain outside this proof.

## Enforcement

[Control.lean](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Control.lean)
models a full FK and trigger build. The initial connection flag is an input.
Changing `foreign_keys` inside BEGIN or a savepoint is ineffective. Enabling
it does not scan existing rows. The timing bit denotes DEFERRABLE INITIALLY
DEFERRED. Other declarations start immediate.

Signed events go to the statement, declared-deferred, or forced-deferred
counter. The statement gate tests the first. Commit and release of a
transaction savepoint test the sum of the other two. Autocommit writes have
both gates. Nested release can succeed with unresolved violations. ROLLBACK
TO restores data and counters and keeps the named savepoint. Failed explicit
commit leaves the transaction open. Successful commit and full rollback clear
the deferral override. In this pin, assigning `defer_foreign_keys=OFF` clears
**both** deferred counters even if the flag was already off.

NO ACTION leaves repair to the applicable gate. RESTRICT rejects at the
parent change even on a declared-deferred FK, except when the PRAGMA override
suppresses the action. CASCADE deletes or copies the new key. SET NULL and SET
DEFAULT assign tuples subject to local and FK checks. `actionFor` skips
disabled, unchanged and nonreferencing cases. `runEdits` sequences induced
writes recursively with a depth budget independent of `recursive_triggers`.
The caller supplies the row editor, changed-key comparison, defaults and
action order. Failure has no successful successor.

`Tracks` requires a zero statement counter and pending debt equal to the
current total. `tracks_initial` characterizes this assumption with zeroed
counters. `writes_commit_valid` proves satisfaction after any sequence of
enabled reference writes using exact changes on a fixed catalog, followed by
successful commit. The trace excludes counter resets. Pre-existing orphans
can cancel new debt, and resets can erase it. Both behaviors have regressions.

## Reproduce

From the project root on Linux with the pinned Lean toolchain, a C compiler,
sha256sum and CPython 3.11+ dynamically linked to libsqlite3.so.0, run

```sh
lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples
tools/sqlite-foreign-key/check.sh
```

The script checks the [vendored amalgamation](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
against SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`,
builds with SQLITE_DEFAULT_FOREIGN_KEYS set to 0 and 1, and verifies the loaded
source ID, compile options and PRAGMA readback. Builds with OMIT_FOREIGN_KEY
(no syntax support) or OMIT_TRIGGER alone (parsed but unenforced) are outside
the profile. Each build compares 5 name cases, 6 index cases, 90 compound
lookups and 40 action/savepoint traces with Lean. Additional SQLite-only
controls cover diagnostics, transaction repair, resets, dirty data, trigger
timing and recursive cascade rollback. The script is opt-in.

[Examples](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Examples.lean)
include kernel proofs `partial_null_exempt`, `split_witness_rejected`,
`declared_restrict_early`, `forced_restrict_waits`, `reset_can_commit_orphan`,
`recursive_delete` and `shallow_delete_rejected`. Executing the grids
provides finite differential evidence. There is no refinement proof from C.

## Limits and next milestone

Table keys inherit their column collations in the current schema. Table-level
overrides, repeated parent columns, parsing and cross-schema resolution are
outside this slice. Scalar coverage excludes REAL, unsupported numeric syntax,
custom collations, non-UTF-8 text comparisons and some mixed storage classes.
The statement model accepts completed candidate writes. It omits VDBE fast
paths, zero-counter skips, error-code selection, prepared statement lifetime,
DDL, conflict handling and exact trigger-stack accounting.

Next, derive incremental events from typed inserts and deletes on a fixed
catalog, proving equality to `changes` for clean input and coherent
comparisons. Parent scans and action matching require their own correspondence
to child lookup, especially with mixed affinities.

## References

* [SQLite foreign keys](https://sqlite.org/foreignkeys.html),
  [rowid aliases](https://sqlite.org/lang_createtable.html#rowids_and_the_integer_primary_key),
  [collations](https://sqlite.org/datatype3.html#collating_sequences).
* [PRAGMA foreign_key_check](https://sqlite.org/pragma.html#pragma_foreign_key_check),
  [defer_foreign_keys](https://sqlite.org/pragma.html#pragma_defer_foreign_keys),
  [savepoints](https://sqlite.org/lang_savepoint.html).
* [3.54.1 source archive](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip).
  In the pinned sqlite3.c see sqlite3FkLocateIndex, fkLookupParent,
  fkScanChildren, fkActionTrigger, OP_FkCounter, OP_FkIfZero, OP_Savepoint,
  sqlite3VdbeCheckFkImmediate/Deferred and PragTyp_FOREIGN_KEY_CHECK.
  Lines 139071 and 146494 cover the override and reset exceptions.
