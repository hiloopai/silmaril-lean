# SQLite clients of concurrent separation logic

**Neel Krishnaswami** developed the source λ_lab calculus in *ssa-v2*,
commit `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/concurrent/model.md` §§5.7–5.8 and `notes/concurrent/proofs-safety.md`.
See the [coverage ledger](../../../docs/projects/compilers/ssa-v2/concurrent.md).
The SQLite models and proofs here are new Silmaril applications of the
[process separation institution](../SeparationInstitution/Thms.lean).
They leave the pinned calculus and its claims unchanged.
See the [Machine guide](../../Machine/SQLiteCSL/README.md) for Sail
mutexes, allocation lifetimes, bulk calls and interleaved byte loops.

## Status queries

The SQLite authors' [public-domain status.c](https://github.com/sqlite/sqlite/blob/version-3.50.4/src/status.c)
in SQLite 3.50.4 has SHA-256
`ed902fad236d6ad2b537dc3810ac959fb6620904cb91bc6d9333337976b30d09`.
`Status.body` follows the successful path of
[sqlite3_status64](https://www.sqlite.org/c3ref/status.html) for one
validated opcode. The addresses are abstract slots for entire 64-bit
words. The caller has selected the relevant initialized mutex. The
model does not interpret C, byte order, partial overlap of words,
API armor, invalid opcodes, pointer arithmetic or the return code.

Import [Thms](Thms.lean) and open `Silmaril.SSA.SQLiteCSL`.

* `visible`, `put_join` and `assign_object` keep the rest of an object
  and every compatible external frame intact. The scheduler can
  interleave between each load and store.
* `state_split` proves that the packed status object owns exactly two
  separated fields. `status_body` and `status_fields` give equivalent
  triples, including the precise new internal values after a reset.
* Separation from the protected fields excludes output pointers into
  those fields. Both output pointers may select the same caller slot.
  `Request.current_result`, `Request.highwater_result` and
  `aliased_run` give the last write and an actual finite execution.
* `protected_body` hides the original values behind a client relation.
  Reset requires closure under replacing the peak with the current value.
  `status64` proves the critical section triple. `Institution.status64`
  establishes satisfaction of the corresponding compound sentence in the
  concrete model, without assumed primitive contracts.
* `concurrent_status64` runs two queries over the same static mutex.
  It instantiates the relation with signed current ≤ peak. This relation
  is a precondition for that example, not a claim about all status opcodes.
  Apply `Process.Triple.sound` for fault freedom of arbitrary finite
  prefixes and restoration of the frame and bank on return. These are
  partial correctness results. They do not imply fairness or progress.

## Proof cost

Build with `lake build --wfail +Silmaril.SSA.SQLiteCSL.Thms`.
With Lean nightly-2026-11-05, client elaboration used the following
heartbeat ranges. Each measurement includes the statement and proof.
It excludes imports and building the reusable theorems.

| Client statement | Proof | Heartbeats, 10 runs |
| --- | --- | ---: |
| Packed object | Apply `status_body` | 38 |
| Two fields | Rewrite both sides with `← state_split`, apply `status_body` | 55–56 |
| Two fields | Apply `status_fields` | 41 |

To reproduce, import the header and `Mathlib.Util.CountHeartbeats`.
Copy the two theorem signatures as anonymous examples with the same
variables, prepend `#count_heartbeats! 10 in` to each, and use the
proofs above with arguments `b r n p out hw`. These small measurements
compare proof elaboration for the same symbolic client. They do not
measure SQLite runtime or kernel checking time.
