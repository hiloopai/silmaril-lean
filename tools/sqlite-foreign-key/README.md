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

The [statement gate theorems](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Statement/README.md)
cover any fixed edge list in an enabled, open, unforced transaction.
Given initial tracking, initially satisfied immediate edges and exact
events, acceptance is equivalent to immediate satisfaction in the
candidate. Pending then equals the deferred recount. The runner also
compares three mixed-timing statement and commit probes with Lean.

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
zero counters. The write-only trace theorem fixes the configuration and
excludes interleaved controls, resets and disabled writes. The
[nested savepoint theorem](#nested-savepoints) extends this to a mixed trace.
The proofs cover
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

## Two overlapping composite references

[IntegerWrites.Composite](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Thms.lean)
uses two rowid tables in a fixed catalog. For example, the tested mixed
timing cascade configuration has these declarations.

```sql
CREATE TABLE p(a INTEGER, b INTEGER, UNIQUE(a,b)) STRICT;
CREATE TABLE c(x INTEGER, y INTEGER,
  FOREIGN KEY(x,y) REFERENCES p(b,a) ON UPDATE CASCADE ON DELETE CASCADE,
  FOREIGN KEY(x,y) REFERENCES p(a,b) DEFERRABLE INITIALLY DEFERRED) STRICT;
```

`(Composite.engine cfg).write connection op` uses the same
[editor and executor](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Engine.lean)
as the single-column profile. Both accept single-row inserts, updates and
deletes. The composite inputs are explicit rowids and pairs of nullable
stored integers. A `Patch` preserves one pair of endpoints. Its occurrence
edits, including child action writes, can be observed under each covered
relation. The plan produces one signed event per FK. `Engine.write_iff`
and `Engine.writeAll_local` apply to both profiles.

* `resolved` checks the two named orders against one UNIQUE key.
  `scan`, `agrees` and `checked_delta` connect both deltas to scalar
  recounts. `partial_null` exempts a child with either component NULL.
  NULL-bearing parent keys may repeat. The legacy ordered D2 FK checker
  is insufficient here, so `commit_clean` uses the permutation-aware
  diagnostics.
* Only the reversed edge may act. `cascade_order` proves the UPDATE
  assignment order. The other edge observes every change even when it
  names the same child columns or the same old parent. `unsupported`
  proves refusal of **all** writes if the second FK declares an action
  other than NO ACTION. This is a profile restriction, including when
  enforcement is off. SQLite supports a wider set of declarations.
* `statement_gate` characterizes acceptance after successful generation,
  with enforcement on, an open transaction and a fresh immediate counter.
  Absent forced deferral only the immediate deltas enter the gate.
  `passive_gate` proves that repairing the acting FK does not excuse
  a new violation of the other immediate FK.
  `mixed_transfer` proves that moving a violation from a deferred FK to
  an immediate FK requires the override even though the total is unchanged.
  The executable example swaps child (2,1) to (1,2) with only parent
  (1,2) present. Commit still needs repair.
* `commit_clean` proves empty diagnostics for both FKs after enabled
  writes and a successful commit, assuming initial tracking and fixed
  configuration. `empty_tracks` supplies the empty initial case.
  Interleaved savepoint operations and PRAGMA changes are outside this proof.

### Proof for two immediate sibling DELETE CASCADEs

[Sibling.schedule](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Sibling/Defs.lean)
is a noncomputable patch for the same two checked STRICT tables. Both
FKs on `c(x,y)` now declare immediate ON DELETE CASCADE. F targets
`p(a,b)`, R targets `p(b,a)`. These are the only edges. The sole
operation is `DELETE FROM p WHERE rowid = ?` with at least one level
of action depth available. There are no user triggers, further actions
or other effects. Mixed policies, RESTRICT and depth zero are outside
the construction. `generator_refuses` proves that the existing
`Composite.engine` still rejects this configuration.

[Theorems](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Sibling/Thms.lean)

* `target_unique` bounds the parent cut by one row. `hit_iff` identifies
  each action against that **old** parent. `null_kept` excludes either
  partial NULL from both cuts.
* The patch erases the parent, then applies the two cuts to the child
  table. `first = true` runs R first. Each `eraseWhere` terminates by
  decreasing row count. `second_pass` selects only matches missed by
  the first pass. `sibling_cascade_exact` gives the surviving populations
  up to permutation by a single filter per table. Each shared occurrence
  is removed once. `orders_agree` preserves multiplicities without
  equating edit traces.
* Given initial satisfaction of both edges, `survivors_valid` proves
  both still hold. `Composite.plan config` observes the same patch in
  fixed R, F order using both scan certificates. `clean_events` proves
  two zero net immediate deltas. Intermediate populations need not
  satisfy the FKs.
* `sibling_statement` applies [`statement_of_plan`](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Statement/Planned/Thms.lean)
  once to the completed candidate. It additionally requires enforcement
  on, an open transaction, forced deferral off and initial `Tracks`
  (immediate counter zero, pending sum equal to recount). The gate
  installs the candidate in the same transaction with pending zero.
  There are no deferred edges, so direct modeled commit succeeds.

### Computable sibling candidate

[`Sibling.candidate d id first depth`](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Sibling/Candidate/Defs.lean)
returns `Except Refusal (Patch d)`. It takes one checked store, a
parent rowid, the action order and the available depth. The parent cut
and both child passes read that store. No caller supplies a parent key,
child matches or event list. The constructor has no connection or
policy argument and does not change `Composite.generate`.

The [candidate theorems](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Sibling/Candidate/Thms.lean)
separate construction from enforcement.

* `candidate_eq_schedule` and `candidate_ok_iff` identify the entire
  successful patch with the proof-only schedule for the same inputs,
  including both edit observations. `candidate_exact` preserves
  survivor multiplicities and `candidate_null` covers either NULL.
* `candidate_depth_zero` gives `.error .depthLimit` even for a missing
  target. At any positive depth construction succeeds. `candidate_absent`
  proves that a missing rowid leaves the whole store unchanged.
* Success alone establishes neither FK satisfaction nor accurate
  counters. `candidate_statement` transfers the two zero immediate
  events and the statement and commit results under the same initial
  validity, tracking and mode premises as `sibling_statement`.

This API assumes the closed profile above and a supplied depth bound.
It does not read DDL, inspect triggers, measure SQLite stack usage,
select a physical index or model storage failures.

Run `bash tools/sqlite-foreign-key/check.sh` from the repository root.
The [kernel examples](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Composite/Sibling/Examples.lean)
cover disjoint hits (F selects rowids 1 and 5, R selects 2), a shared hit
(both select 3), two partial NULLs and a missing parent rowid.
[`Vectors.lean`](Vectors.lean) runs the constructor in both orders and
evaluates the plan, statement and commit on success. The
[SQLite 3.54.1 probes](check.py) compare each clause order with both
computed results, checking full rows, total changes, FK diagnostics and
direct commit. The event and pending checks are model-only.
Diagnostic IDs reverse declaration order on this pin. Neither
IDs nor clause order are used to infer an execution trace. With either
FK build default and either recursive-trigger setting, depth 1 suffices.
At depth 0 fresh EXPLAIN and DELETE fail even for a missing target.
No post-error state, arbitrary scheduling or VDBE correspondence is proved.

## Two distinct named parents

[IntegerWrites.Distinct](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Distinct/Defs.lean)
uses this fixed catalog. The two timing flags vary independently.

```sql
CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT;
CREATE TABLE q(id INTEGER PRIMARY KEY) STRICT;
CREATE TABLE c(k INTEGER,
  FOREIGN KEY(k) REFERENCES p(id),
  FOREIGN KEY(k) REFERENCES q(id) DEFERRABLE INITIALLY DEFERRED) STRICT;
```

The same non-NULL child key needs a witness in **each** parent.
An identical key in the other table cannot substitute. NULL exempts
the child from both references. Both actions are NO ACTION by
construction. Inputs are stored integers, nullable child keys, explicit
rowids and normalized table names. The catalog has no other tables,
indexes or FKs. No competing or recursive actions are covered.

The shared `TableEdit` edits one checked table once. A child edit can
be observed against several unchanged parent populations. A parent
edit uses a scan certificate for its edge and an identity edit on the
other edge. The earlier `Patch` editor also uses these operations.
`perm_valid` justifies moving the selected row to the front under
the equality callback. All profiles use `Engine.write`.

| [Theorem](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Distinct/Thms.lean) | Result |
| --- | --- |
| `parse_iff`, `resolved`, `schema_valid` | Lookup retrieves the actual checked rows by table name. Both resolvers pair the declared child column with the named parent alias. An unknown write target is outside the profile. |
| `catalog_iff` | Satisfaction of the two edges is equivalent to the whole snapshot FK check. |
| `parent_local`, `parent_total`, `checked_delta` | A generated parent insert, update or delete preserves the child and other parent. The other delta is zero. The whole count changes by exactly the named edge's delta. Each delta equals its checked scalar recount difference. |
| `statement_gate`, `commit_catalog` | The composite and distinct profiles share `Engine.two_event_gate`. In an enabled transaction only immediate deltas enter the statement gate unless forced. From initial tracking, a successful enabled write trace and commit imply the catalog check. |

The [examples](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Distinct/Examples.lean)
specialize the tracked transaction gate and show that repairing one of
two missing parents still leaves commit blocked.
In the pin, child writes [look up the named table and its key](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138778-L138783).
Parent writes use the [incoming FK list by table name](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138517-L138519)
to [select scans](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138860-L138901).

## Two levels of DELETE CASCADE

[IntegerWrites.Cascade](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Cascade/Defs.lean)
models this freshly prepared root delete. Both references are immediate.

```sql
CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT;
CREATE TABLE m(id INTEGER PRIMARY KEY REFERENCES p(id) ON DELETE CASCADE) STRICT;
CREATE TABLE l(k INTEGER REFERENCES m(id) ON DELETE CASCADE) STRICT;
DELETE FROM p WHERE id = ?;
```

The two aliases make the root and middle selections unique. Leaves can
share the same key or contain NULL. The schedule computes the following
edits from the old keys.

1. Remove the addressed root. This changes the parent side of `m → p`.
2. Remove the referencing middle row, if present. The **same** checked
   edit changes the child side of `m → p` and the parent side of `l → m`.
3. Remove every leaf referencing that deleted middle row. This changes
   the child side of `l → m`. NULL and unrelated leaves survive.

Those are the only edges and tables. With enforcement disabled only the
root deletion runs. Each call to `TableEdit.eraseWhere` terminates by
decreasing the remaining row count. The chain has two action levels
regardless of the number of siblings. The plan sequences the edits on
each edge and passes both events to `Engine.write` once. In the
[executable example](WriteVectors.lean), intermediate violation counts
are (1,0), then (0,3), then (0,0). These are modeled recounts.

| [Theorem](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Cascade/Thms.lean) | Result |
| --- | --- |
| `resolved`, `catalog_iff`, `checked_counts` | Both named aliases resolve. The edges cover all catalog FKs and their counts agree with scalar lookup. |
| `induced_iff`, `eraseWhere_exact`, `write_exact` | Selection agrees with the existing cascade action. Every accepted write leaves exactly the filtered populations, up to permutation and with multiplicity. |
| `cascade_holds`, `clean_events`, `write_valid` | From valid rows with enforcement on, surviving children retain their witnesses or exemption. Each completed edge has zero net delta and the catalog stays valid. |
| `depth_refused`, `admitted_iff` | With enforcement on, a limit below two returns `.depthLimit` with no successor, even for a missing root. From valid rows and tracked counters the write succeeds exactly at limits of at least two. |

In 3.54.1 the [preparation check](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L160130-L160141)
can return `SQLITE_ERROR` with `triggers nested too deep` before row
selection. The pin places [FK actions after deletion](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L134087-L134098)
and [invokes them with enforcement on](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L139268-L139280).
For this depth refusal the client retains the input. The model excludes
storage failures, cached programs, user triggers, sibling ordering,
branching middle rows, cycles, competing effects and other actions.
It makes no claim about the general runtime frame limit.

## Nested savepoints

[Savepoint.step and run](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Savepoint/Defs.lean)
interleave generated writes with SAVEPOINT, ROLLBACK TO and RELEASE
inside an explicit BEGIN. All profiles use the same `Engine.write`.
The catalog and deferral override stay fixed and enforcement stays on.
Supply normalized savepoint names. These commands run between statements.

| [Theorem](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Savepoint/Thms.lean) | Result |
| --- | --- |
| `begin_tracked`, `run_tracked` | Given initial tracking, the current frame and every retained snapshot track their own rows. Writes use `Engine.write_iff` and `statement_tracks`. |
| `nested_hit` | Both operations discard newer entries. Rollback restores the entire newest matching frame and retains its name. Release removes that entry and preserves the current frame, even with pending violations. |
| `outsideProfile_iff`, `missing_iff` | Disabled enforcement, autocommit and a transaction opened by SAVEPOINT are profile exclusions. Inside the profile, rollback and release report a missing name exactly when it is absent. |
| `retry_tracked` | A client retaining the input of a failed step can continue with tracking. `run` itself stops at the first error. |
| `commit_iff`, `run_commit_valid` | With tracking, the modeled commit gate accepts exactly when all covered edges are satisfied. A successful mixed trace from BEGIN through commit leaves a valid database. |

The immediate counter is zero at each tracked statement boundary.
Rollback restores the declared and forced counters individually.
The tracking equation relates **their sum** to the full recount.
It does not establish a per-counter recount for arbitrary initial states.
[Checked examples](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Savepoint/Examples.lean)
derive the single-key catalog check and empty composite diagnostics
after mixed traces. Another example restores both kinds of debt.

In the [pinned OP_Savepoint](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L100303-L100418),
SQLite saves both deferred counters, searches newest first with
`sqlite3StrICmp`, and reports an absent name with `SQLITE_ERROR`.
Only release of a transaction savepoint tests the deferred FK gate.
Active write statements, busy or storage errors, and virtual table
callbacks are outside the model. PRAGMA changes and full rollback are
outside the mixed trace. Neither the initial tracking assumption nor name
normalization is checked by `step`.

## Full rollback and transaction savepoints

The [savepoint API](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Savepoint/Defs.lean)
also provides `advance` for transactions opened by either BEGIN or
SAVEPOINT. `step` retains its explicit-BEGIN restriction and delegates
to `advance`. A SAVEPOINT opened in autocommit is a **transaction
savepoint**. Even the first SAVEPOINT inside BEGIN is nested.

`Live` specializes `Tracked` to a fixed transaction origin and optional
outer name. The origin must satisfy the covered FKs with zero counters.
Current and nested frames may still have pending violations. These
conditions are proof assumptions. Opening a transaction does not scan
the database. `Closed` records zero counters, no transaction, no
deferral override, enabled enforcement and tracking of the final rows.

| [Theorem](../../Silmaril/Semantics/SQLite/Relational/ForeignKey/Savepoint/Thms.lean) | Result |
| --- | --- |
| `save_live`, `begin_live` | Establish the origin and tracking when starting clean, with enforcement on and zero counters. |
| `outer_hit`, `nested_hit` | The newest nested match shadows the outer name. Otherwise outer RELEASE uses the commit gate. ROLLBACK TO the outer name restores the origin, clears the nested stack and keeps the transaction and override. |
| `deferred_iff`, `outer_attempt` | An unshadowed outer release reports `.deferred` exactly when the covered edges are unsatisfied. Under the retry policy this leaves the entire input intact. Success closes with the current rows. |
| `advance_preserves`, `attempts_preserve` | Generated writes, savepoints and retries preserve either the live transaction with the same origin and mode or a closed state. Attempts after closure are outside the profile. |
| `full_rollback`, `closed_valid` | Full ROLLBACK from a live state closes with the original rows, even with pending debt. Every such closed state satisfies the covered edges. |

In the pin, [outer RELEASE](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L100345-L100371)
checks [both deferred counters](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90776-L90784)
before changing autocommit or popping entries.
[Full ROLLBACK](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L100444-L100489)
closes the savepoints and [clears both counters and the override](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L189901-L189904).
The retry policy retains input for modeled refusals only. Busy, storage
and I/O failures have no modeled successor or retention guarantee.

## Reproduce

From the project root on Linux with the pinned Lean toolchain, a C compiler,
sha256sum and CPython 3.11+ dynamically linked to libsqlite3.so.0, run

```sh
lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Thms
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
on these clean traces. The composite suite adds 83 traces with 1,463
observations per build. It recovers the diagnostic FK ids from
foreign_key_list, compares both edges separately and includes savepoint
rollback, failed commits and repair. Two nested traces add 44 observations
per build. They set the override once on an empty transaction, exercise
duplicate names (A/a), repeated rollback, release through a newer name,
missing names, immediate rejection, failed commits and repair.
Seven more traces add 115 observations per build. A nested name shadows
the transaction savepoint. An FK-blocked outer release preserves a
newer savepoint. The client then repairs and retries, rolls back to
the outer name, or rolls back fully. A BEGIN trace undoes a cascade.
Eight distinct-parent traces add 151 observations per build. They
cross the two timing flags with forced deferral, recover FK ids by
table name, and check the declared columns and actions. They include a
NULL child, a transfer of debt between edges, two children sharing a
key, parent loss and repair, local conflicts and commit retry.
The preceding two-edge suites partition diagnostic rows by declaration and override
to compare all three modeled counters. SQLite's internal counters are
unobserved. The cascade suite adds seven traces and 37 observations.
It crosses limits 0, 1 and 2 with recursive_triggers off and on, and
checks disabled enforcement separately. SQLite-only controls confirm
the preparation error with EXPLAIN, retry at a higher limit and full
rollback. A separate instrumented run observes AFTER DELETE callbacks
at the leaf, middle and root levels. Other controls show full rollback restoring a
pre-existing orphan and a page-limited write returning SQLITE_FULL
and losing the transaction. Other controls cover diagnostics, resets,
trigger timing and recursive cascade rollback. The script is opt-in.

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

Next, justify observation of a single induced child rewrite against
another parent table before admitting actions in the distinct-parent
profile. More general catalogs need complete edge enumeration and
comparison coherence between parent scans, action matching and child
lookup, especially with mixed affinities.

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
