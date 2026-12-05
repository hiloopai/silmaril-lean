module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Defs

/-!
# Typed clean-EXEC shared-snapshot replay for generated XADD

This module defines a typed clean-EXEC replay profile for nonempty FIFO batches
of the generated-XADD command family. All slots in an EXEC share one explicit
`UInt64` command-time snapshot, matching the Redis 8.12.0 `enterExecutionUnit`
nesting guard: the outer `call()` takes the snapshot at nesting 0→1; each inner
`call()` for queued commands transitions 1→2 and skips the snapshot.

## Model

A batch is a **nonempty** list of `Generated.Command`. The snapshot `now : UInt64`
is supplied once for the entire EXEC. Execution threads the store sequentially
through FIFO slots, with each slot using `Generated.step now` at the same `now`.
Errors are preserved as replies and do not stop the batch.

The key distinction from `ClockedReplay.SnapshotTrace` (which pairs each command
with its own timestamp) is that here one snapshot is **replicated** to all slots:
`batch.map (now, ·)` forms the trace. This is a semantic constraint, not merely
an optimization — two independently assigned slot times could produce results
disallowed by the shared-snapshot model (see the `counterexample` section in
Checks).

## Origin vs execution time

Queued origin (the position in the client's command queue) is the structural
index into the FIFO. Execution time is the shared `commandTimeSnapshot()` from
EXEC's `enterExecutionUnit`. The model keeps these separate: the FIFO ordering
comes from the queued commands, while `now` is the EXEC-level snapshot. No
per-slot timestamp is supplied or allowed.

## Reuse

This module composes `Data.TypedExec.batchLog` for FIFO slot pairing,
`State.Legal` for the relational characterization, and
`ClockedReplay.replayTrace` / `ClockedReplay.TraceResult` for the executable
and relational trace replays. It does not introduce a new replay engine.

## Scope exclusions

Typed-only this tranche: no wire/RESP2 transaction parser, no queue-time
admission errors, no DISCARD/WATCH/expiry, no generated trim, no inline
encoding, and no general transaction refactor.

Sources (pinned at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `enterExecutionUnit` (src/server.c line 1450): nesting guard
* `execCommand` (src/multi.c lines 127–257): FIFO iteration
* `call()` (src/server.c lines 4222–4290): inner nesting 1→2
* `streamNextID` (src/t_stream.c lines 349–358): reads `commandTimeSnapshot()`
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

/-! ## Nonempty FIFO batch -/

/-- A nonempty FIFO batch of generated-XADD commands, as queued during MULTI. -/
structure Batch where
  head : Generated.Command
  tail : List Generated.Command
  deriving DecidableEq, Repr

/-- Convert a batch to its underlying list. Always nonempty. -/
def Batch.toList (b : Batch) : List Generated.Command := b.head :: b.tail

/-- The number of commands in the batch. Always at least 1. -/
def Batch.length (b : Batch) : Nat := b.toList.length

theorem Batch.length_pos (b : Batch) : 0 < b.length :=
  Nat.zero_lt_succ _

theorem Batch.toList_ne_nil (b : Batch) : b.toList ≠ [] :=
  List.cons_ne_nil _ _

/-! ## Shared-snapshot trace -/

/-- Form the uniform snapshot trace: one `now` replicated to every slot.
This is the semantic constraint that all EXEC slots share one
`commandTimeSnapshot()`. -/
def sharedTrace (now : UInt64) (batch : Batch) : ClockedReplay.SnapshotTrace :=
  batch.toList.map (now, ·)

/-- The shared trace has the same length as the batch. -/
theorem sharedTrace_length (now : UInt64) (batch : Batch) :
    (sharedTrace now batch).length = batch.length := by
  simp [sharedTrace, Batch.toList, Batch.length]

/-- The commands in the shared trace are exactly the batch commands. -/
theorem sharedTrace_commands (now : UInt64) (batch : Batch) :
    (sharedTrace now batch).map Prod.snd = batch.toList := by
  simp [sharedTrace]

/-- Every timestamp in the shared trace is `now`. -/
theorem sharedTrace_uniform (now : UInt64) (batch : Batch) :
    ∀ tc ∈ sharedTrace now batch, tc.1 = now := by
  intro tc h
  simp [sharedTrace] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-! ## Executable replay -/

/-- Execute a batch with a shared snapshot. Each slot runs `Generated.step now`
at the same `now`, threading the store. Errors are preserved as replies. -/
def execBatch (now : UInt64) (store : Store) (batch : Batch) :
    List Response × Store :=
  let trace := sharedTrace now batch
  let (ops, final) := ClockedReplay.replayTrace store trace
  (ops.map State.Op.resp, final)

/-- Execute a batch returning the full operation log (with IDs and requests). -/
def execBatchFull (now : UInt64) (store : Store) (batch : Batch) :
    List (State.Op (UInt64 × Generated.Command) Response) × Store :=
  ClockedReplay.replayTrace store (sharedTrace now batch)

/-- Extract just the responses from the batch execution. -/
def execResponses (now : UInt64) (store : Store) (batch : Batch) :
    List Response :=
  (execBatch now store batch).1

/-! ## Relational specification -/

/-- The relational characterization of a shared-snapshot EXEC batch.

A `BatchResult` holds when:
1. The operations form a legal sequential run of `Generated.timedStep` from
   the initial store
2. The requests match the shared trace (uniform `now` paired with each command)
3. The response list has the same length as the batch

This composes `ClockedReplay.TraceResult` with the shared-trace constraint. -/
def BatchResult (now : UInt64) (store₀ : Store) (batch : Batch)
    (ops : List (State.Op (UInt64 × Generated.Command) Response))
    (store₁ : Store) : Prop :=
  ClockedReplay.TraceResult store₀ (sharedTrace now batch) ops store₁

/-- The FIFO-paired relational specification: the batch result with responses
extracted and matched against a reply list. This is the iff target. -/
def ExecResult (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) : Prop :=
  ∃ ops, BatchResult now store₀ batch ops store₁ ∧
    ops.map State.Op.resp = replies

/-! ## Per-slot step function -/

/-- The per-slot step function: `Generated.step now` curried to the shared snapshot.
This is the handler each FIFO slot uses. -/
def slotStep (now : UInt64) (store : Store) (cmd : Generated.Command) :
    Response × Store :=
  Generated.step now store cmd

/-! ## Origin indexing -/

/-- The structural occurrence index: slot `i` in the batch corresponds to
command `i` in the FIFO. Origin indexing recovers the queued command from
the operation's request by projecting out the shared timestamp. -/
def originIndex (ops : List (State.Op (UInt64 × Generated.Command) Response))
    (i : Nat) : Option Generated.Command :=
  (ops[i]?).map (·.req.2)

/-! ## Clock erasure -/

/-- Whether every command in a batch is clock-insensitive. When this holds,
the shared snapshot value is irrelevant: any `now` produces the same
responses and final store. -/
def batchClockInsensitive (batch : Batch) : Prop :=
  ∀ cmd ∈ batch.toList, ClockedReplay.isClockInsensitive cmd = true

instance (batch : Batch) : Decidable (batchClockInsensitive batch) :=
  inferInstanceAs (Decidable (∀ cmd ∈ batch.toList, ClockedReplay.isClockInsensitive cmd = true))

/-! ## Independent-snapshot model (for counterexample) -/

/-- A trace where each slot has its own independently assigned timestamp.
This is strictly more permissive than `sharedTrace`: any shared trace is
an independent trace where all timestamps happen to agree, but an independent
trace can have different timestamps per slot. -/
def independentTrace (timestamps : List UInt64) (commands : List Generated.Command) :
    ClockedReplay.SnapshotTrace :=
  timestamps.zip commands

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

end
