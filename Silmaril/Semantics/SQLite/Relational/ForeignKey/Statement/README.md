# Immediate and deferred checks for a completed statement

Import [Statement.Thms](Thms.lean) in the
`Silmaril.SQLite.Relational.ForeignKey` namespace. The
[edge filters](Defs.lean) preserve occurrences, including multiple
obligations on one row. The database type and edge list are arbitrary.

## Premises

* The connection has enforcement enabled, an open transaction and
  `force = false`. There is no mode or catalog change during the step.
* Initially [`Tracks`](../Control.lean) holds. The immediate counter is
  zero and the sum of the declared and forced counters equals the full
  violation count. Every immediate edge must also hold initially.
  `ThreeEdges.initial_immediate_needed` exhibits an abstract tracked
  state with an immediate orphan where a zero-change statement passes.
* The caller supplies a completed candidate `b` and proves
  `events = changes edges s.current.db b`. Each occurrence contributes
  its timing bit and its signed change in violations. To apply this to
  a catalog, cover every relevant edge and all effects in the endpoints.
  An aggregate delta alone cannot justify the event list. Candidate
  generation, local checks and action scheduling precede this gate.

## Results

* `statement_iff_immediate_valid` characterizes acceptance by satisfaction
  of every immediate edge in `b`. The unforced immediate counter changes
  by the difference of the immediate recounts, even across mixed timings.
* `statement_deferred_recount` uses `statement_tracks` to show that
  success installs `b` in the same transaction and pending equals the
  deferred recount. Only the sum of the two pending counters is specified.
* `statement_commit_iff_deferred_valid` characterizes commit on that
  successor by satisfaction of every deferred edge in `b`.

**Refusal and rollback.** A refused modeled statement returns `none`.
No new frame or counter value is supplied. A refused commit on an
accepted successor also returns `none`. Full `Connection.rollback` on a
known open transaction restores its origin, ends the transaction and
clears counters and the override. Zero counters track the restored rows
only if the origin satisfies all edges. The gate proofs make no claim
about SQLite's state after an error, storage failures or rollback success.

## Pinned controls

Run [`tools/sqlite-foreign-key/check.sh`](../../../../../../tools/sqlite-foreign-key/check.sh)
from the repository root. The [Lean examples](Examples.lean) and
[SQLite probes](../../../../../../tools/sqlite-foreign-key/check.py) use
one child value and three NO ACTION parents. Counts follow parent names
`(i,d,e)`. Only `i` is immediate. Each transaction starts at key 0 and
updates to key 1, giving counts `(0,1,0)`.

| Candidate key | Counts | Statement | COMMIT |
|---|---|---|---|
| 2 | (1,0,0) | Refused despite unchanged total | Skipped |
| 3 | (0,1,1) | Accepted | Refused |
| 0 | (0,0,0) | Accepted | Accepted |

A separate in-memory connection with FKs off supplies the hypothetical
candidate's diagnostics. The enabled connection checks the statement
result, retained row, diagnostics and transaction status. After either
refusal the test explicitly rolls back to key 0. It never attempts commit
after a refused statement. Diagnostic counts do not reveal private counters.

SQLite 3.54.1 has distinct [counter updates](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L104087-L104099)
and [boundary checks](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90776-L90784).
The runner verifies the source and both FK build defaults. The controls
are finite evidence. This result supplies no executable enforcement,
physical index selection or correspondence with arbitrary SQLite programs.
