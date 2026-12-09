module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Thms
public import Silmaril.Servers.Redis.Data.TypedExec.Thms

/-!
# Typed nonempty mixed FIFO batch: clean EXEC over clocked XADD + list commands

This module defines a typed nonempty mixed FIFO batch that combines the
#9039 mixed standalone profile (clocked bare-* XADD + clock-free list commands
on a shared `Data.Store`) with the #8044/#8982 clean-EXEC shared-snapshot
pattern (`Data.TypedExec`).

## Model

A batch is a **nonempty** list of `MixedSlot`s, where each slot is either
a generated XADD command (`Generated.Command`) or a list command
(`Data.Lists.Request`). One `UInt64` command-time snapshot is supplied for the
entire EXEC: generated XADD slots derive their stream IDs from it; list slots
ignore it. This matches the Redis 8.12.0 `enterExecutionUnit` nesting guard:
the outer `call()` takes the snapshot at nesting 0→1; each inner `call()` for
queued commands transitions 1→2 and skips the snapshot.

## Argv restriction

The `ListArgv.Name` domain covers only nonblocking list commands: `LPUSH`,
`LPOP`, `LLEN`, `LINDEX`, `LRANGE`, `LSET`, `LINSERT`, `LPOS`, `LREM`,
`LTRIM`, `LPUSHX`, `RPUSH`, `RPUSHX`, `RPOP`, `LMOVE`, `RPOPLPUSH`, `LMPOP`,
`LMOVEM`. Blocking commands (`BLPOP`, `BLMOVE`, etc.) are explicitly outside
the ListArgv grammar (rejected as `.unsupportedCommand`). The batch theorem
restricts the legacy side to this nonblocking fragment via explicit syntax
guard: every legacy slot carries a `Data.Lists.Request` rather than the full
`WireHistory.Request`, so no hash, set, or nondeterministic command can appear.

## WRONGTYPE

Both command families operate on the same `Data.Store`. Cross-family
interactions arise naturally within the FIFO:
- Slot 0: `XADD key * f v` creates a stream value at `key`
- Slot 1: `RPUSH key value` on the same `key` returns WRONGTYPE and
  leaves the store unchanged
- Slot 2: `RPUSH other value` on a different key succeeds

Runtime WRONGTYPE leaves the store at the failing slot unchanged without
dropping later slots, preserving the FIFO sequential semantics.

## Bridge to standalone #9039 `listReplay`

`FramedSlots` witnesses that wire bytes encode the batch's typed slots as
individual wire frames, each classified by `classifyArgv`. Given such a
framing, `listReplay_of_framed` shows that the #9039 `listReplay` with
`List.replicate batch.length now` returns the same replies, final store
and untouched suffix as `mixedExecBatch`. The premise is structural (the
bytes decode to the slots) — it does not assume replay success.

## Bridge to `TypedExec.atomicWith`

`atomicWith_iff_mixedExecBatch` is the direct biconditional: for arbitrary
replies and final store, `TypedExec.atomicWith (slotAtomic ...) store₀
(.exec batch.toList) (.exec replies) store₁` holds iff `mixedExecBatch`
produces `(replies, store₁)`. `BatchResult` unfolds to the `.exec` branch
of `atomicWith`, so the biconditional is a simple corollary of
`mixedExecBatch_iff`.

The relationship is **not** conflation with all concurrent histories: the batch
runs at a single supplied timestamp with FIFO ordering. No interleaving of
other clients or concurrent operations is modeled.

## Nonempty vs `TypedExec.Action`

`Batch` enforces nonempty via `head : MixedSlot` + `tail : List MixedSlot`.
`TypedExec.Action.exec` takes a plain `List Req` which can be empty; the
nonempty invariant is the batch layer's concern, not the outer EXEC frame's.

## Scope exclusions

- General dirty queues (rejected MULTI commands, queue errors)
- WATCH/DISCARD/dirty CAS
- Full connection machinery (multi-client, pipeline)
- Expiry integration
- Nondeterministic hash/set commands (HGETALL permutation, SPOP choice)
- Transactions beyond the generated-XADD + nonblocking-list grammar
- Sorted sets, bitmaps, keyspace, foundation strings in slots
- Wire MULTI ... EXEC envelope parsing (batch is typed; the per-slot wire bridge
  `listReplay_of_framed` takes a framing witness, not an envelope)
- Narrative documentation (Neon follow-up)

## `Generated.Command` scope

`Generated.Command` covers bare-* and ms-* `XADD` with optional `NOMKSTREAM`,
one required field-value pair and additional pairs. It does not cover explicit-ID
XADD, XREAD, XRANGE, XLEN, XTRIM or any non-XADD stream command.

## Source evidence

Pinned at Redis commit 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2 (source reading,
not runtime probes):
* `enterExecutionUnit` (src/server.c line 1450): nesting guard
* `execCommand` (src/multi.c lines 127–257): FIFO iteration
* `call()` (src/server.c lines 4222–4290): inner nesting 1→2
* `streamNextID` (src/t_stream.c lines 349–358): reads `commandTimeSnapshot()`
* List handlers (src/t_list.c): RPUSH, LPUSH, LLEN, etc. — type check rejects
  non-list values with WRONGTYPE, leaving store unchanged
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-! ## Typed mixed slot -/

/-- A single FIFO slot in a mixed batch: either a generated XADD command
(clocked, uses the shared snapshot) or a list command (clock-free, ignores
the snapshot). This is an explicit syntax guard: no hash, set, or
nondeterministic command can appear. -/
inductive MixedSlot where
  /-- A generated XADD command. Uses the shared `now` for stream ID derivation. -/
  | generated (cmd : Generated.Command)
  /-- A nonblocking list command. Ignores the shared snapshot. -/
  | list (request : Data.Lists.Request)
  deriving Repr

/-! ## Nonempty FIFO batch -/

/-- A nonempty FIFO batch of mixed slots, as queued during MULTI. -/
structure Batch where
  head : MixedSlot
  tail : List MixedSlot
  deriving Repr

/-- Convert a batch to its underlying list. Always nonempty. -/
def Batch.toList (b : Batch) : List MixedSlot := b.head :: b.tail

/-- The number of slots in the batch. Always at least 1. -/
def Batch.length (b : Batch) : Nat := b.toList.length

theorem Batch.length_pos (b : Batch) : 0 < b.length :=
  Nat.zero_lt_succ _

theorem Batch.toList_ne_nil (b : Batch) : b.toList ≠ [] :=
  List.cons_ne_nil _ _

/-! ## Per-slot step function -/

/-- Step one mixed slot against the shared store. Generated XADD uses the
shared snapshot `now`; list commands use `Data.Lists.step` which is functional
and always total on list requests.

This is the fundamental per-slot handler. `Generated.step` may return WRONGTYPE
when a key holds a non-stream value; `Data.Lists.step` may return WRONGTYPE when
a key holds a non-list value. In both cases, the store is unchanged at that slot
and later slots proceed normally. -/
def slotStep (limits : Limits) (now : UInt64) (store : Store) :
    MixedSlot → Response × Store
  | .generated cmd => Generated.step now store cmd
  | .list request => Data.Lists.step limits store request

/-! ## Executable batch replay -/

/-- Execute a list of slots sequentially, threading the store.
Returns the list of replies (in FIFO order) and the final store. -/
def runSlots (limits : Limits) (now : UInt64) (store : Store) :
    List MixedSlot → List Response × Store
  | [] => ([], store)
  | slot :: rest =>
    let (reply, next) := slotStep limits now store slot
    let (replies, final) := runSlots limits now next rest
    (reply :: replies, final)

/-- Execute a mixed batch with a shared snapshot. Each slot runs `slotStep`
at the same `now`, threading the store through FIFO order. Errors (including
WRONGTYPE) are preserved as replies and do not stop the batch. -/
def mixedExecBatch (limits : Limits) (now : UInt64) (store : Store) (batch : Batch) :
    List Response × Store :=
  runSlots limits now store batch.toList

/-! ## Relational specification -/

/-- The per-slot atomic step relation, derived from the functional `slotStep`.
Since both `Generated.step` and `Data.Lists.step` are total deterministic
functions, this relation is functional. -/
def slotAtomic (limits : Limits) (now : UInt64) :
    State.Atomic Store MixedSlot Response :=
  State.Atomic.ofFun (slotStep limits now)

/-- A clean EXEC wrapping the mixed FIFO. This is the outer-level typed EXEC
atomic action on the same `TypedExec.atomicWith` pattern as #8044/#8982.
A single-command outer action runs `slotStep`; an EXEC carries a nonempty
FIFO of mixed slots. -/
def execAtomic (limits : Limits) (now : UInt64) :
    State.Atomic Store (TypedExec.Action MixedSlot) (TypedExec.ActionReply Response) :=
  TypedExec.atomicWith (slotAtomic limits now)

/-! ## Batch result specification -/

/-- A typed batch result: the FIFO runs as a legal sequential trace from the
initial store, the replies match in length, and the final store is determined
by the sequential execution.

This is the relational characterization of a clean EXEC on the mixed FIFO.
The `State.Legal` prefix records each slot as a `State.Op` with its structural
index, connecting to `TypedExec.batchLog`. -/
def BatchResult (limits : Limits) (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) : Prop :=
  batch.length = replies.length ∧
    State.Legal (slotAtomic limits now) store₀ (TypedExec.batchLog batch.toList replies) store₁

/-! ## Clock sensitivity -/

/-- Whether a mixed slot is clock-sensitive. Generated XADD slots use the
shared snapshot; list slots are always clock-free. -/
def isClockSensitive : MixedSlot → Bool
  | .generated _ => true
  | .list _ => false

/-- A batch is clock-free when every slot is a list command. -/
def batchClockFree (batch : Batch) : Prop :=
  ∀ slot ∈ batch.toList, isClockSensitive slot = false

instance (batch : Batch) : Decidable (batchClockFree batch) :=
  inferInstanceAs (Decidable (∀ slot ∈ batch.toList, isClockSensitive slot = false))

/-! ## Wire-framing witness -/

/-- Wire bytes encode a sequence of mixed slots as individual wire frames.
Each slot's wire frame decodes (via `classifyArgv`) to that typed slot.

This is the structural premise for the `listReplay` bridge: the bytes contain
one frame per slot, in order, with an untouched suffix. It does not assume
replay success — it is a property of the byte stream alone. -/
inductive FramedSlots : Bytes → List MixedSlot → Bytes → Prop where
  /-- No slots: the bytes are entirely the suffix. -/
  | nil (suffix : Bytes) : FramedSlots suffix [] suffix
  /-- A generated XADD frame: the argv satisfies `ClockedGenerated.decode`. -/
  | generated {wire argv rest cmd slots suffix} :
    Redis.Wire.Frame wire argv →
    StreamArgv.ClockedGenerated.decode argv = some (.ok cmd) →
    FramedSlots rest slots suffix →
    FramedSlots (wire ++ rest) (.generated cmd :: slots) suffix
  /-- A list command frame: the argv satisfies `WireHistory.decode` as a list
  request (via `WireHistory.ofList`). The ClockedGenerated disjointness
  (`decode_disjoint`) ensures the XADD decoder does not claim these argvs. -/
  | list {wire argv rest request slots suffix} :
    Redis.Wire.Frame wire argv →
    WireHistory.decode argv = .ok (WireHistory.ofList request) →
    FramedSlots rest slots suffix →
    FramedSlots (wire ++ rest) (.list request :: slots) suffix

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec

end
