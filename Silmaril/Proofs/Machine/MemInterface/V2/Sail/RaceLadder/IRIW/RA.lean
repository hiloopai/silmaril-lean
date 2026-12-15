module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Control
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs

open Silmaril.X86.MemoryModel.Tso

private theorem control_split :
    ∃ q, Visible.Runs (program address).schedule start word q ∧
      done q ∧ (q.regs false, q.regs true) = splitResult := by
  refine ⟨_, schedule (.cons (.store _ false rfl) (.cons (.store _ true rfl)
    (.cons (.first _ false 1 rfl) (.cons (.second _ false 1 0 rfl)
    (.cons (.first _ true 1 rfl) (.cons (.second _ true 1 0 rfl) (.nil _))))))), ?_, rfl⟩
  intro i
  cases i <;> exact ⟨rfl, 1, 0, rfl⟩

private theorem store_one (s : RA.State Thread) (t : Thread) (a k : Nat)
    (hk : 0 < k) (hf : s.history k = none) (hv : s.view t a < k) :
    RA.Step s (.store t a [1]) (RA.store s t a [1] k) := by
  refine .store _ _ _ _ _ hk hf ?_
  intro x hx
  have : x = a := by simp only [RA.InSpan, List.length_singleton] at hx; omega
  simpa [this]

private theorem load_one (s : RA.State Thread) (t : Thread) (a k : Nat) (b : Byte)
    (hd : RA.atView s (fun _ => k) a = some b)
    (hl : RA.acquire s (fun _ => k) (s.view t) a 1 a ≤ k) (hu : k ≤ s.latest a) :
    RA.Step s (.load t a [b]) (RA.load s t a [b] (fun _ => k)) := by
  refine .load _ _ _ _ _ (by simp [readMem, hd]) ?_
  intro x hx
  have : x = a := by simp only [RA.InSpan, List.length_singleton] at hx; omega
  subst x
  exact ⟨hl, hu⟩

/-- Each first read imports just its own writer's release view. The
other byte can still be read at stamp zero. -/
private theorem memory_split : ∃ s, Execution RA.Step (RA.initial Litmus.zeroMem) word s := by
  refine ⟨_, .cons (store_one _ _ _ 1 ?_ rfl ?_) (.cons (store_one _ _ _ 2 ?_ rfl ?_)
    (.cons (load_one _ _ _ 1 _ rfl ?_ ?_) (.cons (load_one _ _ _ 0 _ rfl ?_ ?_)
    (.cons (load_one _ _ _ 2 _ rfl ?_ ?_) (.cons (load_one _ _ _ 0 _ rfl ?_ ?_) (.nil _))))))⟩
  all_goals decide

theorem ra_allowed : ∃ q u, Runs .ra (program address) start q Litmus.zeroMem word u ∧
    done q ∧ (q.regs false, q.regs true) = splitResult := by
  obtain ⟨q, ctrl, result⟩ := control_split
  obtain ⟨s, run⟩ := memory_split
  exact ⟨q, _, (RA.runs_iff ..).mpr ⟨ctrl, s, run, rfl⟩, result⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs
