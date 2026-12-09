module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Thms
meta import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs

/-! Checked witnesses for the typed nonempty mixed FIFO batch over
clocked XADD + list commands.

Each `example` is verified by the kernel. No axiom use and no `sorry`.

The witnesses cover:
1. **Mixed batch with WRONGTYPE**: XADD creates stream, RPUSH on same key gets
   WRONGTYPE, RPUSH on different key succeeds — all within one EXEC batch
2. **Clock sensitivity**: same batch at different timestamps produces different
   stream IDs for the XADD slot
3. **Clock-free batch**: a list-only batch is insensitive to the timestamp
   (via `clockFree_insensitive` theorem)
4. **Store threading**: the final store after the batch has the expected values
   at each key, including WRONGTYPE-unchanged keys
5. **Batch length**: the reply count matches the slot count
6. **Reverse WRONGTYPE**: list command creates value, then XADD on same key
   gets WRONGTYPE
7. **TypedExec.atomicWith bridge**: the batch is a single outer-level atomic
   EXEC step under `TypedExec.atomicWith`
8. **WRONGTYPE preserves store**: the store after a WRONGTYPE slot is unchanged
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.ListArgv (ascii)

-- Keys and values used throughout the witnesses
private def streamKey : Key := ascii "s"
private def listKey : Key := ascii "q"
private def otherKey : Key := ascii "other"
private def f : Bytes := ascii "f"
private def v : Bytes := ascii "v"
private def x : Bytes := ascii "x"
private def y : Bytes := ascii "y"
private def empty : Store := Store.empty

/-! ### 1. Mixed batch with WRONGTYPE

A four-slot batch at timestamp 1000:
1. `XADD s * f v` → creates stream at `s`, returns ID `1000-0`
2. `RPUSH s x` → WRONGTYPE (key `s` holds a stream), store unchanged
3. `RPUSH q x` → creates list at `q`, returns integer 1
4. `LLEN q` → reads list at `q`, returns integer 1

This demonstrates:
- Generated XADD uses the shared snapshot (time = 1000)
- WRONGTYPE from list command on stream key does not abort the batch
- Later slots see the store from earlier slots
- Clock-free list commands ignore the timestamp
-/

private def mixedBatch : Batch :=
  ⟨.generated (.xadd streamKey .auto (f, v) [] false),
   [.list (.inr (.rpush streamKey x [])),
    .list (.inr (.rpush listKey x [])),
    .list (.inr (.llen listKey))]⟩

private def afterXaddSlot : Store :=
  empty.write streamKey (some (.stream ⟨[⟨⟨1000, 0⟩, (f, v), []⟩], ⟨1000, 0⟩⟩))

private def afterRpushSlot : Store :=
  afterXaddSlot.write listKey (some (.list x []))

private def expectedReplies : List Response :=
  [.ok (⟨1000, 0⟩ : Stream.ID).reply,
   .error .wrongType,
   .ok (.integer 1),
   .ok (.integer 1)]

set_option maxHeartbeats 32000000 in
/-- Mixed batch: XADD→stream, RPUSH→WRONGTYPE, RPUSH(q)→1, LLEN(q)→1. -/
theorem mixedBatchResult :
    mixedExecBatch Limits.default 1000 empty mixedBatch =
      (expectedReplies, afterRpushSlot) := by cbv

/-! ### 2. Clock sensitivity

The same batch at timestamp 2000 produces stream ID `2000-0` instead of `1000-0`. -/

private def afterXadd2000 : Store :=
  empty.write streamKey (some (.stream ⟨[⟨⟨2000, 0⟩, (f, v), []⟩], ⟨2000, 0⟩⟩))

private def afterRpush2000 : Store :=
  afterXadd2000.write listKey (some (.list x []))

private def expectedReplies2000 : List Response :=
  [.ok (⟨2000, 0⟩ : Stream.ID).reply,
   .error .wrongType,
   .ok (.integer 1),
   .ok (.integer 1)]

set_option maxHeartbeats 32000000 in
/-- Same batch at time 2000 → stream ID 2000-0. -/
theorem clockSensitive :
    mixedExecBatch Limits.default 2000 empty mixedBatch =
      (expectedReplies2000, afterRpush2000) := by cbv

/-- The derived IDs differ: `1000-0 ≠ 2000-0`. -/
example : (⟨1000, 0⟩ : Stream.ID) ≠ (⟨2000, 0⟩ : Stream.ID) := by decide

/-! ### 3. Clock-free batch: list-only

A list-only batch is insensitive to the timestamp. -/

private def listOnlyBatch : Batch :=
  ⟨.list (.inr (.rpush listKey x [])),
   [.list (.inr (.rpush listKey y [])),
    .list (.inr (.llen listKey))]⟩

/-- Clock-free batch: `batchClockFree` holds for the list-only batch. -/
example : batchClockFree listOnlyBatch := by decide

/-- Both timestamps produce the same result (via the clock-free theorem). -/
theorem listOnlyClockFree :
    mixedExecBatch Limits.default 0 empty listOnlyBatch =
    mixedExecBatch Limits.default 9999 empty listOnlyBatch :=
  clockFree_insensitive (by decide)

/-! ### 4. Store threading

After the mixed batch, the store has exactly: stream at `s`, list at `q`,
no key at `other`. -/

example : afterRpushSlot streamKey =
    some (.stream ⟨[⟨⟨1000, 0⟩, (f, v), []⟩], ⟨1000, 0⟩⟩) := rfl

example : afterRpushSlot listKey = some (.list x []) := rfl

example : afterRpushSlot otherKey = none := rfl

/-! ### 5. Batch length

The reply count matches the slot count. -/

/-- The batch has 4 slots. -/
example : mixedBatch.length = 4 := rfl

/-- The result has 4 replies (via the theorem). -/
example : (mixedExecBatch Limits.default 1000 empty mixedBatch).1.length = 4 :=
  mixedExecBatch_length Limits.default 1000 empty mixedBatch

/-! ### 6. Reverse WRONGTYPE: list then XADD on same key

Slot 0 creates a list, slot 1 XADD on same key gets WRONGTYPE. -/

private def reverseBatch : Batch :=
  ⟨.list (.inr (.rpush listKey x [])),
   [.generated (.xadd listKey .auto (f, v) [] false)]⟩

private def afterReverseList : Store :=
  empty.write listKey (some (.list x []))

set_option maxHeartbeats 16000000 in
/-- RPUSH then XADD on same key: XADD gets WRONGTYPE. -/
theorem reverseWrongtype :
    mixedExecBatch Limits.default 1000 empty reverseBatch =
      ([.ok (.integer 1), .error .wrongType], afterReverseList) := by cbv

/-! ### 7. TypedExec.atomicWith bridge

The batch produces a legal sequential run under `slotAtomic`. -/

set_option maxHeartbeats 32000000 in
/-- The mixed batch result satisfies the TypedExec atomicWith pattern. -/
theorem mixedBatchAtomicWith :
    TypedExec.atomicWith (slotAtomic Limits.default 1000) empty
      (.exec mixedBatch.toList) (.exec expectedReplies) afterRpushSlot :=
  mixedExecBatch_atomicWith Limits.default 1000 empty mixedBatch

/-! ### 8. WRONGTYPE preserves store

When RPUSH hits WRONGTYPE at slot 1, the store from slot 0 passes through
unchanged to slot 2. This confirms WRONGTYPE does not corrupt the store. -/

set_option maxHeartbeats 16000000 in
/-- The store after slots 0-1 equals the store after slot 0 alone
(WRONGTYPE does not modify). -/
theorem wrongtypePreservesStore :
    (mixedExecBatch Limits.default 1000 empty
      ⟨.generated (.xadd streamKey .auto (f, v) [] false),
       [.list (.inr (.rpush streamKey x []))]⟩).2 = afterXaddSlot := by cbv

/-! ### 9. BatchResult iff at concrete trace

Apply the iff theorem in both directions on the concrete mixed batch. -/

set_option maxHeartbeats 32000000 in
/-- Forward iff: executable → BatchResult. -/
theorem mixedBatchSpec :
    BatchResult Limits.default 1000 empty mixedBatch expectedReplies afterRpushSlot :=
  (mixedExecBatch_iff Limits.default 1000 empty mixedBatch expectedReplies afterRpushSlot).mpr
    mixedBatchResult

/-- Backward iff: BatchResult → executable. -/
theorem mixedBatchExec :
    mixedExecBatch Limits.default 1000 empty mixedBatch =
      (expectedReplies, afterRpushSlot) :=
  (mixedExecBatch_iff Limits.default 1000 empty mixedBatch expectedReplies afterRpushSlot).mp
    mixedBatchSpec

/-! ### 10. `atomicWith_iff_mixedExecBatch` biconditional at concrete trace

The biconditional between `TypedExec.atomicWith` and `mixedExecBatch` applied
in both directions on the concrete mixed batch. -/

/-- Forward: `atomicWith` → executable via the biconditional. -/
theorem mixedBatchAtomicIffForward
    (h : TypedExec.atomicWith (slotAtomic Limits.default 1000) empty
      (.exec mixedBatch.toList) (.exec expectedReplies) afterRpushSlot) :
    mixedExecBatch Limits.default 1000 empty mixedBatch =
      (expectedReplies, afterRpushSlot) :=
  (atomicWith_iff_mixedExecBatch Limits.default 1000 empty mixedBatch
    expectedReplies afterRpushSlot).mp h

/-- Backward: executable → `atomicWith` via the biconditional. -/
theorem mixedBatchAtomicIffBackward :
    TypedExec.atomicWith (slotAtomic Limits.default 1000) empty
      (.exec mixedBatch.toList) (.exec expectedReplies) afterRpushSlot :=
  (atomicWith_iff_mixedExecBatch Limits.default 1000 empty mixedBatch
    expectedReplies afterRpushSlot).mpr mixedBatchResult

/-! ### Note on `listReplay_of_framed` concrete witness

A concrete `FramedSlots` witness requires constructing RESP inline wire frames
(raw bytes satisfying `Wire.Frame`) and proving `ClockedGenerated.decode` /
`WireHistory.decode` equalities on the decoded argv. This wire-level encoding
is exercised by the Wire and Mixed standalone test suites; the typed batch
bridge `listReplay_of_framed` is verified generically above. -/

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec
