# Two named foreign keys from one SQLite image

Import [DistinctForeignKeyImage.Thms](Thms.lean). The namespace is
`Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage`.
[Definitions](Defs.lean) · [Integer editor](../../../../Semantics/SQLite/Relational/ForeignKey/IntegerWrites/Distinct/Thms.lean)

## Admission

Pass the result of [WholeImage.read](../../Integrity/WholeImage/README.md)
to `inspect?` after physical admission. Preserve physical errors separately.
`none` means that the profile was declined. On `some b`, use `b.db`,
`b.profile.declarations`, `b.profile.reports` and `b.engine`.
An admitted image can contain violations.

The caller supplies an immutable, sidecar-free main database in rollback
format. The consumer reuses the [single-FK image](../ForeignKeyImage/README.md)
object checks and cell projections. It sorts complete objects into binary
name order, checks their names, owners and distinct roots, and requires
exactly three tables. Parent aliases use signed rowids with physical NULL
slots. The sole child slot is a nullable integer. All three full row lists
pass the existing local table checks.

The local renderer uses the existing `Sources` and `Declarations` types.
It identifies eight complete SQL triples. The parent statements are
`CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT` and the same text for
`q`. The child text is `CREATE TABLE c(k INTEGER, {first}, {second}) STRICT`.
Each clause is `FOREIGN KEY(k) REFERENCES {name}(id) {timing}` with a
literal space before the timing, even when timing is empty. Each parent
occurs once. Timing is empty or `DEFERRABLE INITIALLY DEFERRED`. Both
actions are implicitly NO ACTION.

The recognized triple selects the existing fixed three-table D2 catalog.
There is no separate candidate metadata input or general schema projection.
The declaration for each parent resolves by table and column name against
that catalog. The named population comes from the corresponding tree.

## Orders and guarantees

| Source clauses | Diagnostic IDs for (p, q) | Editor slots for (p, q) |
| --- | --- | --- |
| p then q | (1, 0) | (0, 1) |
| q then p | (0, 1) | (0, 1) |

In SQLite 3.54.1, [creation](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L130527-L130618)
prepends each FK and assigns timing to the new head.
[foreign_key_list](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146828-L146856)
numbers that chain from zero.
[foreign_key_check](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L146921-L146967)
uses the same chain and emits the corresponding ID. Timing is absent
from the list PRAGMA. Diagnostic result order is outside this contract.

| Checked results | Meaning |
| --- | --- |
| `recognize_iff`, `refusal_iff`, `inspect_iff` | The complete texts must match. Admission also requires the checked catalog and populations. |
| `Catalog.provenance`, `Catalog.coverage`, `Bound.populations`, `child_preserved` | All four assemblies come from the same parsed image. No object or row is omitted. The child projection preserves its rowid and value. |
| `Profile.complete`, `positions`, `by_key`, `resolved` | The source keys and timed edges cover the entire editor catalog. Matching the owner and full named key finds exactly one declaration. It resolves to the named parent, column pairing and edge. |
| `Profile.reports_eq`, `Profile.swapped`, `Bound.swapped` | The existing diagnostic projection labels every violation with its parent and ID. Reversing clauses flips IDs and preserves named timing and the entire modeled executor. Comparison of execution results requires identical inputs. |
| `Profile.statement_gate`, `Profile.mixed_refusal` | In an enabled transaction with a fresh immediate counter, a locally accepted edit faces one gate for both deltas. With forced deferral off, mixed timing and two new violations imply refusal. |
| `Bound.zero_tracks_iff`, `Bound.commit_catalog` | Zero counters track exactly a clean initial catalog. A successful enabled run of modeled writes from this initial frame followed by accepted commit preserves FK validity. |

## Ordered coverage at implicit commit

The [autocommit theorems](Autocommit/Thms.lean) use the same `Bound`.
The D2 keys carry no policy. The recognized profile supplies whole
declarations with NO ACTION on update and delete and independent timing.
[`Profile.catalogOrder`](Autocommit/Defs.lean) follows the child's keys,
matching the owner, parent name and both ordered column lists.
`Profile.by_key` gives one match per key. `Profile.catalog_order`
preserves every source occurrence and shows neither parent declares an FK.
`Bound.ordered_edges` resolves those declarations and recovers the exact
engine list, including timings and named row projections, from the catalog
sources. This projection is only for recognized profiles.

`Bound.write_autocommit_iff` starts at the clean image with zero
counters, enforcement on, forced deferral off and no transaction.
Given successful local generation, the write succeeds exactly when the
candidate's entire catalog satisfies its FKs. The successor is the
finished connection. No caller supplies edges or asserts completeness.
Neither FK schedules an induced write. Other actions, user triggers and
changes to the catalog are outside this result.

For all eight clean profiles the runner inserts 8 (only p has it) and
7 (both parents have it) in independent autocommit probes. A separate
FK-disabled copy exposes candidate diagnostics. The enabled write of 8
fails even when q is deferred. Swapping clauses changes q's diagnostic
ID and leaves it second in the engine. Omitting q or repeating p makes
8 legal in SQLite. The image inspector refuses both altered declarations
as well as an added CASCADE or an extra table.

## A rejected statement can affect SQLite's next commit

Keep p immediate, q deferred and forced deferral off. In an explicit
transaction insert one child whose non-NULL key is absent from both
parents. In the pinned tests the statement fails with
`SQLITE_CONSTRAINT_FOREIGNKEY` in both clause orders. Rows stay unchanged
and `foreign_key_check` is empty.

| Clause order | Subsequent SQLite COMMIT |
| --- | --- |
| p immediate, q deferred | Refused, transaction remains open |
| q deferred, p immediate | Accepted |

Swapping the named timings reverses these outcomes. On refused commit,
rollback and a fresh transaction with commit succeed. See the pinned
[single-row INSERT path](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138281-L138297).
The modeled editor returns an error with **no successor**. Reusing the
old connection to predict commit after this error would be unsound.
The suite checks these continuations separately in SQLite. The proofs
do not characterize post-error counters, general SQL, arbitrary actions,
reader byte semantics or SQLite bytecode.

## Reproduction

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Autocommit.Thms
bash tools/sqlite-foreign-key/check.sh
```

The [oracle](../../../../../tools/sqlite-foreign-key/check.py) serializes
in-memory databases and sends immutable bytes to the
[driver](../../../../../tools/sqlite-foreign-key/DistinctImageVectors.lean).
Each probe uses a fresh in-memory copy. Under both FK build defaults,
the matrix covers eight clean profiles, two initially violating images,
all six physical creation orders and four valid SQLite refusals. The
clean swaps hold table roots and populations fixed. Each clean image
exercises three orphan inserts, two named deletes and one valid insert.
Post-edit rows and diagnostic tuples are compared as bags with IDs intact.
