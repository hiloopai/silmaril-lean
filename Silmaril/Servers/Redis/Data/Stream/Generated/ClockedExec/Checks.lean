module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Thms

/-! Kernel-checked witnesses for typed clean-EXEC shared-snapshot replay of
generated XADD.

Each `example` below is verified by `rfl`, `decide` or `cbv` — the kernel fully
reduces both sides, so there is no axiom use and no `sorry`.

The witnesses cover:
1. **Same empty stream, sequential bare-\* at one time**: same-ms consecutive IDs
2. **Two fresh different keys**: show same time directly
3. **Inner runtime error continues**: error preserved, batch continues
4. **Counterexample**: two independent slot times allow a disallowed result
5. **Clock erasure**: insensitive batch ignores the shared snapshot
6. **Nonempty invariant**: batch length is always positive
7. **Response count**: reply list matches batch length
8. **Origin indexing**: slot position recovers the queued command
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

private def key₁ : Key := [107, 49]  -- "k1"
private def key₂ : Key := [107, 50]  -- "k2"
private def pair : Bytes × Bytes := ([102], [118])
private def empty : Store := Store.empty

private def cmd₁ := Generated.Command.xadd key₁ .auto pair
private def cmd₂ := Generated.Command.xadd key₂ .auto pair

private def batch₁ : Batch := ⟨cmd₁, [cmd₁, cmd₁]⟩
private def batch₂ : Batch := ⟨cmd₁, [cmd₂]⟩

/-! ### 1. Same empty stream, sequential bare-* at one time → same-ms consecutive IDs

Three bare-* XADDs to the same empty stream at time 1000: the shared snapshot
produces consecutive IDs `(1000, 0)`, `(1000, 1)`, `(1000, 2)`. -/

example : execResponses 1000 empty batch₁ =
    [.ok (⟨1000, 0⟩ : ID).reply, .ok (⟨1000, 1⟩ : ID).reply,
     .ok (⟨1000, 2⟩ : ID).reply] := rfl

/-- Two bare-* at the same time starting from empty: first gets `(t, 0)`,
second gets `(t, 1)` via successor (time does not advance within EXEC). -/
example : execResponses 42 empty ⟨cmd₁, [cmd₁]⟩ =
    [.ok (⟨42, 0⟩ : ID).reply, .ok (⟨42, 1⟩ : ID).reply] := rfl

/-! ### 2. Two fresh different keys show same time directly

Two bare-* XADDs to different empty keys at the same shared snapshot: both
start their stream at `(now, 0)`, demonstrating the shared time directly. -/

example : execResponses 7777 empty batch₂ =
    [.ok (⟨7777, 0⟩ : ID).reply, .ok (⟨7777, 0⟩ : ID).reply] := rfl

/-- Both entries start at the same millisecond because the shared snapshot is the same. -/
example : (execResponses 7777 empty batch₂).head? =
    some (.ok (⟨7777, 0⟩ : ID).reply) := rfl

example : (execResponses 7777 empty batch₂).tail.head? =
    some (.ok (⟨7777, 0⟩ : ID).reply) := rfl

/-! ### 3. Inner runtime error continues

A wrong-type error at a slot does not stop the batch. The error is preserved
as a reply, and subsequent slots continue with the same store. -/

/-- Set up a store with a string at key₁ so XADD there fails with WRONGTYPE. -/
private def wrongTypeStore : Store :=
  empty.write key₁ (some (.string [118]))

private def errorBatch : Batch :=
  ⟨Generated.Command.xadd key₁ .auto pair, -- will fail: WRONGTYPE
   [Generated.Command.xadd key₂ .auto pair]⟩  -- will succeed on fresh key₂

example : execResponses 500 wrongTypeStore errorBatch =
    [.error .wrongType, .ok (⟨500, 0⟩ : ID).reply] := rfl

/-- The error preserves the store for that slot: the string at key₁ survives. -/
example : (execBatch 500 wrongTypeStore errorBatch).2 key₁ =
    some (.string [118]) := rfl

/-- The successful slot writes its stream: key₂ has the new entry. -/
example : match (execBatch 500 wrongTypeStore errorBatch).2 key₂ with
    | some (.stream _) => true
    | _ => false := rfl

/-! ### 4. Counterexample: two independent slot times allow a disallowed result

Under the shared-snapshot model at time 5, two bare-* XADDs to the same empty
key produce `(5, 0)` and `(5, 1)` (consecutive, same ms).

Under independent assignment with times [5, 10], the second slot uses time 10
and produces `(10, 0)` instead — a different millisecond. This result is
impossible under the shared model: no single `now` can produce both `(5, 0)`
and `(10, 0)` from the same starting stream. -/

private def twoCmd : Batch := ⟨cmd₁, [cmd₁]⟩

/-- Shared snapshot: both see time 5. -/
example : execResponses 5 empty twoCmd =
    [.ok (⟨5, 0⟩ : ID).reply, .ok (⟨5, 1⟩ : ID).reply] := rfl

/-- Independent times [5, 10]: first sees 5, second sees 10. -/
example : ClockedReplay.replayResponses empty
    (independentTrace [5, 10] twoCmd.toList) =
    [.ok (⟨5, 0⟩ : ID).reply, .ok (⟨10, 0⟩ : ID).reply] := rfl

/-- The second slot under the shared model at time 5 produces `(5, 1)`. -/
example : (execResponses 5 empty twoCmd) =
    [.ok (⟨5, 0⟩ : ID).reply, .ok (⟨5, 1⟩ : ID).reply] := rfl

/-- The second slot under independent [5, 10] produces `(10, 0)` — different ms. -/
example : ClockedReplay.replayResponses empty
    (independentTrace [5, 10] twoCmd.toList) =
    [.ok (⟨5, 0⟩ : ID).reply, .ok (⟨10, 0⟩ : ID).reply] := rfl

/-- The concrete mismatch: shared gives IDs `(5, 1)` where independent gives `(10, 0)`.
These are structurally different IDs, so the independent model admits a trace that
no single shared snapshot can produce. -/
example : (⟨5, 1⟩ : ID) ≠ (⟨10, 0⟩ : ID) := by decide

/-- No single shared time produces the independent [5, 10] result.
At time 10, both slots start from time 10; at time 5, both from time 5.
Neither matches first=`(5,0)` and second=`(10,0)` simultaneously. -/
example : execResponses 10 empty twoCmd =
    [.ok (⟨10, 0⟩ : ID).reply, .ok (⟨10, 1⟩ : ID).reply] := rfl

/-- The first-slot ID at time 10 differs from time 5: `(10, 0) ≠ (5, 0)`. -/
example : (⟨10, 0⟩ : ID) ≠ (⟨5, 0⟩ : ID) := by decide

/-! ### 5. Clock erasure: insensitive batch ignores the shared snapshot -/

private def msBatch : Batch :=
  ⟨Generated.Command.xadd key₁ (.milliseconds 100) pair,
   [Generated.Command.xadd key₂ (.milliseconds 200) pair]⟩

/-- A batch of `<ms>-*` commands is clock-insensitive. -/
example : batchClockInsensitive msBatch := by decide

/-- Different shared snapshots produce the same responses. -/
example : execBatch 0 empty msBatch = execBatch 999 empty msBatch := rfl

/-! ### 6. Nonempty invariant -/

example : batch₁.length = 3 := rfl
example : 0 < batch₁.length := by decide
example : batch₁.toList ≠ [] := List.cons_ne_nil _ _

/-! ### 7. Response count matches batch length -/

example : (execResponses 1000 empty batch₁).length = batch₁.length := rfl
example : (execResponses 500 wrongTypeStore errorBatch).length = errorBatch.length := rfl

/-! ### 8. Origin indexing: slot position recovers the queued command -/

example : originIndex (execBatchFull 1000 empty batch₁).1 0 = some cmd₁ := rfl
example : originIndex (execBatchFull 1000 empty batch₁).1 1 = some cmd₁ := rfl
example : originIndex (execBatchFull 1000 empty batch₁).1 2 = some cmd₁ := rfl

/-- Out-of-bounds index returns none. -/
example : originIndex (execBatchFull 1000 empty batch₁).1 3 = none := rfl

/-- Mixed batch: slot 0 is key₁, slot 1 is key₂. -/
example : originIndex (execBatchFull 7777 empty batch₂).1 0 = some cmd₁ := rfl
example : originIndex (execBatchFull 7777 empty batch₂).1 1 = some cmd₂ := rfl

/-! ### 9. NOMKSTREAM missing-key null in EXEC

NOMKSTREAM on a missing key returns null and does not create the stream.
The batch continues to subsequent slots. -/

private def nomkBatch : Batch :=
  ⟨Generated.Command.xadd key₁ .auto pair [] true,  -- NOMKSTREAM on missing key₁
   [Generated.Command.xadd key₂ .auto pair]⟩          -- normal XADD on fresh key₂

/-- NOMKSTREAM null + successful XADD. -/
example : execResponses 300 empty nomkBatch =
    [.ok .null, .ok (⟨300, 0⟩ : ID).reply] := rfl

/-- Missing key₁ remains absent. -/
example : (execBatch 300 empty nomkBatch).2 key₁ = none := rfl

/-- key₂ gets the new stream. -/
example : match (execBatch 300 empty nomkBatch).2 key₂ with
    | some (.stream _) => true
    | _ => false := rfl

/-! ### 10. Bridge to TypedExec.atomicWith

The bridge theorem connects `ExecResult` to `TypedExec.atomicWith`, proving
that the FIFO is a single atomic outer EXEC step. These kernel witnesses
exercise the bridge at a concrete batch. -/

/-- The bridge forward direction: ExecResult implies atomicWith at a concrete batch. -/
example : ExecResult 1000 empty batch₁
    (execResponses 1000 empty batch₁)
    (execBatch 1000 empty batch₁).2 →
  TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep 1000)) empty
    (.exec batch₁.toList) (.exec (execResponses 1000 empty batch₁))
    (execBatch 1000 empty batch₁).2 :=
  (execResult_iff_atomicWith 1000 empty batch₁ _ _).mp

/-- The bridge backward direction: atomicWith implies ExecResult. -/
example : TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep 7777)) empty
    (.exec batch₂.toList) (.exec (execResponses 7777 empty batch₂))
    (execBatch 7777 empty batch₂).2 →
  ExecResult 7777 empty batch₂
    (execResponses 7777 empty batch₂)
    (execBatch 7777 empty batch₂).2 :=
  (execResult_iff_atomicWith 7777 empty batch₂ _ _).mpr

/-- The bridge is a concrete iff. -/
example : ExecResult 42 empty ⟨cmd₁, [cmd₁]⟩
    [.ok (⟨42, 0⟩ : ID).reply, .ok (⟨42, 1⟩ : ID).reply]
    ((execBatch 42 empty ⟨cmd₁, [cmd₁]⟩).2) ↔
  TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep 42)) empty
    (.exec [cmd₁, cmd₁]) (.exec [.ok (⟨42, 0⟩ : ID).reply, .ok (⟨42, 1⟩ : ID).reply])
    ((execBatch 42 empty ⟨cmd₁, [cmd₁]⟩).2) :=
  execResult_iff_atomicWith 42 empty ⟨cmd₁, [cmd₁]⟩ _ _

/-! ### 11. General origin corollary

The origin corollary generalizes the concrete indexing checks: for any legal
replay ops from a `BatchResult`, position `i` recovers `batch.toList[i]?`. -/

/-- Origin corollary at a concrete batch: position 0 of the sound ops is cmd₁. -/
example : originIndex (execBatchFull 1000 empty batch₁).1 0 = batch₁.toList[0]? :=
  originIndex_eq 1000 empty _ batch₁ _ (execBatch_sound 1000 empty batch₁) 0

/-- Origin corollary at a concrete batch: position 1 of the sound ops is cmd₁. -/
example : originIndex (execBatchFull 1000 empty batch₁).1 1 = batch₁.toList[1]? :=
  originIndex_eq 1000 empty _ batch₁ _ (execBatch_sound 1000 empty batch₁) 1

/-- Origin corollary at a concrete mixed batch: position 1 is cmd₂. -/
example : originIndex (execBatchFull 7777 empty batch₂).1 1 = batch₂.toList[1]? :=
  originIndex_eq 7777 empty _ batch₂ _ (execBatch_sound 7777 empty batch₂) 1

/-- Origin corollary out of bounds: returns none. -/
example : originIndex (execBatchFull 1000 empty batch₁).1 3 = batch₁.toList[3]? :=
  originIndex_eq 1000 empty _ batch₁ _ (execBatch_sound 1000 empty batch₁) 3

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec
