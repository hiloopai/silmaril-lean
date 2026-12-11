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

## From resolved tables to integer writes

[BoundWrites](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/BoundWrites/Defs.lean)
connects the [name and key binder](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Resolved/README.md)
to the existing single-key integer editor. `prepare? schema declarations`
requires a resolved schema and the complete FK declarations for the same
database. In this profile the list contains exactly
`[("c", explicit IntegerWrites.fk policy)]`. The returned `Ready` value
provides `write connection op`. It takes no policy override. Use
`validate? schema declarations cached` when reusing a configuration.
An admission refusal returns `none` before any write. It is separate
from a SQLite statement or commit error.

Only the following two ordinary tables are admitted. The policy can
select timing and actions on this one reference.

```sql
CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT;
CREATE TABLE c(k INTEGER REFERENCES p(id)) STRICT;
```

The adapter checks the exact normalized names, both column positions,
STRICT INTEGER types, effective BINARY collation and ordinary rowid
layouts. It requires supplied columns with no declared default,
collation or NOT NULL modifier. SET DEFAULT therefore uses NULL.
Extra FKs, omitted parent columns, extra tables, indexes, checks,
views, triggers and generated columns are outside the profile.

| [Theorem](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/BoundWrites/Thms.lean) | Result |
| --- | --- |
| `prepare_iff`, `selected`, `declaration_agrees` | Admission is equivalent to the existence of the certificate. Slot zero binds across every stored row population. Lookup from the supplied declaration yields that same binding, the editor's key pair and its policy. |
| `config_of`, `validate_iff`, `mismatch` | The executor configuration is derived from the declaration. A different timing, action or default prevents reuse. |
| `comparison`, `satisfaction_iff` | The bound parent comparison agrees with scalar lookup. NULL exemption or a matching parent is equivalent to the D2 FK check. |
| `write_of`, `write_iff`, `commit_holds` | Execution equals the existing editor, including refusals. Accepted writes agree with the recount gate. An enabled, initially tracked write trace and successful commit imply satisfaction. |

**Policy provenance.** [Resolved.Table](../../Silmaril/Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)
has no FK field. D2 retains the child key and parent names. Neither
representation retains actions or initial timing. `policy_independent`
proves that the very same resolved schema can admit another policy
when the supplied declaration changes. To recover SQL policy, an upstream
producer must return the complete ordered declarations for each owner
with evidence that each slot retains its source key, ON DELETE,
ON UPDATE and initial timing. This adapter trusts that input.

The pinned source records [actions and initial timing](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L130572-L130618)
separately. [foreign_key_list](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146828-L146865)
shows the actions and omits the timing. The
[test vectors](BoundVectors.lean) vary timing and both actions independently
between NO ACTION and CASCADE. Each build compares 24 statement and
commit probes, then checks that each of 24 rejected cache mismatches
would predict a different result. SQLite never receives the cache.
Run `lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Thms`
and `tools/sqlite-foreign-key/check.sh`.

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

## Incremental enforcement

The [typed edit](../../Silmaril/Semantics/Relational/ForeignKey/Incremental/Defs.lean)
describes the two row projections before and after one edge changes.
Inserting an unmatched child contributes +1. Inserting a parent subtracts
the number of referencing children. Reversal negates an edit's delta,
composition adds deltas and row permutations have zero cost in violations.
The parent scan requires `Exclusive`. Otherwise a child could retain an
old witness and the scan would overcount. NULL-bearing keys cannot produce
this overlap.

`Edit.delta_eq` proves equality to the change in the full violation count.
`Plan.events_eq` lifts this to a list of edges, preserving timing and
multiplicity. Neither proof requires initially valid data.

The [SQLite proofs](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Incremental/Thms.lean)
derive exclusivity for a parent using these hypotheses.

* Every position of the chosen key occurs in the resolved pairs.
* Under `Coherent`, a non-NULL child component matching two non-NULL
  parent components implies equality under the parent key comparison.
* The parent has no conflict with any remaining row under that key.
  `exclusive_of_valid` obtains this from table validity and membership
  in the declared PRIMARY KEY or UNIQUE keys. External indexes can use
  `exclusive_of_unique` with separate evidence about their contents.

Each step of `LocalWrites` supplies a plan on the **actual** projections
before and after the editor runs. `localWrites_refine` and
`localWrites_commit_valid` use the event equality and `writes_commit_valid`
to prove satisfaction after commit with initial tracking. The certificate
covers all edges including side effects. An editor must construct the plan.
This does not identify SQLite's internal counter instructions with the
plan or infer coherence for arbitrary scalar callbacks.

## Generated writes for STRICT integer keys

[IntegerWrites](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Thms.lean)
implements a fixed catalog with these two D2 tables.

```sql
CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT;
CREATE TABLE c(k INTEGER REFERENCES p(id)) STRICT;
```

`Config` supplies the timing, update/delete actions and a constant default
(integer or NULL) for this one FK. `Store` contains two checked tables.
`Store.snapshot` exposes their actual rows at the declared names.
`schema_valid`, `lookup` and `resolved` justify the selected key and
column pairing. There is no projection from arbitrary DDL to this catalog.

`write cfg connection op` takes a row operation. It needs no caller-supplied
plan, scan certificate or replacement snapshot. Child inserts specify a
rowid and key. Parent inserts specify the alias value. Updates and deletes
address a single rowid. Missing targets and unchanged parent keys have no
effect. Row order is immaterial. The generator uses a permutation to remove
one occurrence, composes removal and insertion on update, and visits the
old children for actions before testing the statement gate. Local validity
checks may recheck a whole table. FK events use single-row lookups and
parent scans. This is a correctness model without a performance guarantee.

| Result | What it establishes |
| --- | --- |
| `coherent`, `scalar_integer`, `agrees`, `exclusive` | Equality agrees with the partial D1 scalar comparison on active stored keys. Parent validity supplies scan exclusivity. |
| `checked_delta`, `move_events` | The generated signed delta equals the difference of two defined scalar recounts. The plan preserves the edge timing. |
| `write_iff` | For a generated candidate the incremental statement gate accepts exactly the successors of the recount gate. |
| `writeAll_local`, `commit_holds` | An enabled successful sequence produces a `LocalWrites` trace. With accurate initial counters and successful commit, the D2 catalog FK check passes. |

`empty_tracks` discharges the initial condition for an empty store with
zero counters. The trace theorem fixes the configuration and excludes
interleaved controls, resets and disabled writes. Savepoint and PRAGMA
behavior in the generated traces is tested separately. The proofs cover
this editor's results. They do not prove the correctness of SQL parsing,
the action schedule, or correspondence to SQLite bytecode.

The input contract is stored signed 64-bit integers, plus NULL for the
child. `.unsupported` covers other inputs, even on a missing update
target. It is distinct from `.localConstraint`, early `.restricted`
and statement-gate `.foreignKey`. On error retain the input connection.
SQLite can accept numeric text by coercion and NULL by automatic rowid
allocation. The model explicitly refuses both. No triggers, recursive
edges, multirow statements, other constraints or conflict clauses are
modeled by this editor.

## Reproduce

From the project root on Linux with the pinned Lean toolchain, a C compiler,
sha256sum and CPython 3.11+ dynamically linked to libsqlite3.so.0, run

```sh
lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Examples
tools/sqlite-foreign-key/check.sh
```

The script checks the [vendored amalgamation](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
against SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`,
builds with SQLITE_DEFAULT_FOREIGN_KEYS set to 0 and 1, and verifies the loaded
source ID, compile options and PRAGMA readback. Builds with OMIT_FOREIGN_KEY
(no syntax support) or OMIT_TRIGGER alone (parsed but unenforced) are outside
the profile. Each build compares 5 name cases, 6 index cases, 90 compound
lookups, 40 action/savepoint traces and one incremental repair trace with
Lean. The latter checks signed changes against diagnostic counts and
observes failed and successful commits. A further 41 generated write traces
compare 732 observations per build, including rowids, key values, failure
classes, transaction state, deferral and the rowids reported by
foreign_key_check. Pending counts are compared to the diagnostic recount
on these clean traces. Additional SQLite-only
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

Next, extend generation to composite keys and multiple edges sharing
a write, with per-component comparison proofs. SQLite parent scans and action matching
require their own correspondence to child lookup, especially with mixed
affinities.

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
