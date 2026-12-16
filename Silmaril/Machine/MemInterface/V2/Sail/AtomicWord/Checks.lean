module

import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Thms
import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Instruction.Thms

/-! Positive and negative checks at the shared byte and Sail request boundaries. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

open V2.X86 Silmaril.X86.MemoryModel.Tso

private def key : Futex.Addr := ⟨0, by decide, by decide⟩
private def held := put Litmus.zeroMem key 1

example : bytes 0x12345678 = [0x78, 0x56, 0x34, 0x12] := by decide

private def short : Mem := fun x => if x < 3 then some 0 else none

example (m : Mem) (e : Event Bool) (v : Futex.Word) :
    ¬ sc true (fast key) v e short m :=
  fun h => nomatch (sc_iff.mp h).2.1

-- A queued payload store disables the releasing RMW, even though its
-- address is disjoint from the lock. A FIFO commit re-enables the release.
private def queued := enqueue (xembed held) false 4 [1]
private def drained : XState Bool := ⟨writeMem held 4 [1], Function.update queued.buffer false []⟩
private def releasedTSO := { drained with memory := put drained.memory key 0 }

example (s : XState Bool) (e : Event Bool) (v : Futex.Word) :
    ¬ tso false (unlock key) v e queued s :=
  fun h => nomatch (tso_iff.mp h).2.1

example : XFlush queued drained ∧
    tso false (unlock key) 1 ⟨false, unlock key, 1⟩ drained releasedTSO ∧
      releasedTSO.memory 4 = some 1 :=
  ⟨.head _ false 4 [1] [] rfl, tso_iff.mpr ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

-- The writer publishes a payload at byte 4. The reader is initially
-- stale there. Acquiring the word transfers the writer's lower bound.
private def write : V2.Cmd x86Config := .write 1 0 ⟨writeAcc, 4, ()⟩ (fun _ => 1) Fin.elim0
private def payload := RA.store (RA.initial held) false 4 [1] 1
private def give : Event Bool := ⟨false, unlock key, 1⟩
private def take : Event Bool := ⟨true, fast key, 0⟩
private def releasedRA := commit payload give 2
private def acquired := commit releasedRA take 3

example : RA.handler false write (.ok ()) (.store false 4 [1]) (RA.initial held) payload :=
  ⟨.store _ _ rfl _ _, .store _ _ _ _ 1 (by decide) rfl (fun _ _ => Nat.zero_lt_succ 0)⟩

private theorem four {x : Nat} (h : RA.InSpan key.val 4 x) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  change 0 ≤ x ∧ x < 4 at h
  omega

private theorem release_step : ra false (unlock key) 1 give payload releasedRA := by
  refine ⟨rfl, rfl, ?_, 2, rfl, by decide, rfl⟩
  intro x hx
  rcases four hx with rfl | rfl | rfl | rfl <;> decide

private theorem acquire_step : ra true (fast key) 0 take releasedRA acquired := by
  refine ⟨rfl, rfl, ?_, 3, rfl, by decide, rfl⟩
  intro x hx
  rcases four hx with rfl | rfl | rfl | rfl <;> decide

example : releasedRA.view true 4 = 0 ∧ 1 ≤ acquired.view true 4 :=
  ⟨rfl, ra_handoff release_step acquire_step rfl 4⟩

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord
