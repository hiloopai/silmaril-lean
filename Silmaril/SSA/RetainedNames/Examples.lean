module

import Silmaril.SSA.RetainedNames.TwoReads.Thms

/-!
# Using the retained-name rule

These examples use only the public API. The list at address 0 points to address 1.
-/

open SSA SSA.Nom SSA.SepAlg SSA.Machine SSA.GhostHeap SSA.LockNames
open Silmaril.SSA.RetainedNames

-- Releasing the list can leave the thread empty-handed and still remembering 1.
example : (TwoReads.reading ℕ).Reaches (TwoReads.thread 0) (emp, Kn.some ∅)
    (TwoReads.rest 0 1) (emp, Kn.some (∅ ∪ supp (cell2 0 1))) :=
  (TwoReads.after_release (by decide : (1 : ℕ) ≠ 0) ∅).reaches

example (D : Finset ℕ) (h : Supports (↑D : Set ℕ) (TwoReads.rest (0 : ℕ) 1)) : 1 ∈ D :=
  TwoReads.retained (by decide) h

-- Reacquiring the same list can take the branch that faults in both readings.
example : (TwoReads.reading ℕ).Faults (TwoReads.thread 0) (emp, Kn.some ∅) ∧
    (shared (HM ℕ) (TwoReads.context 0)).Faults (TwoReads.thread 0) (cell2 0 1, Free.some {()}) :=
  ⟨TwoReads.local_faults (by decide : (1 : ℕ) ≠ 0) ∅, TwoReads.shared_faults 0 1⟩

local instance : SepAlg (Heap ℕ × Free Unit) := (lockAlg (𝔸 := ℕ)).toSepAlg

-- Two acquire-release clients have a triple on that same lock and a possible exit.
example :
    let L := TwoReads.context (0 : ℕ)
    let c := roundTrip (GS ℕ) L ()
    let σ := scheduler L (heapSched.ghost (fun _ : Unit => Unit))
    let Q := restored L () {emp}
    let w := (cell2 0 1, Free.some {()})
    (shared (HM ℕ) L).Triple (σ.inter c c)
      (star (up Unit (star {emp} {emp})) (LockInv (locks (HM ℕ) L)))
      (starPost (upPost Unit (parPost ℕ Q Q)) (LockInv (locks (HM ℕ) L))) ∧
    (shared (HM ℕ) L).Exits (σ.inter c c) w ∅ ((), ()) w :=
  ⟨TwoReads.two_roundTrips 0, inter_roundTrip_exits _ () _
    (withGhost_noInvent heap_noInvent Heap.w1) _ (Finset.mem_singleton_self ())⟩

-- In the local semantics the heap can be restored without restoring the outcome.
example : (TwoReads.reading ℕ).out (roundTrip (GS ℕ) (TwoReads.context 0) ()) (emp, Kn.some {0}) ≠
    (TwoReads.reading ℕ).out (Tree.ret ()) (emp, Kn.some {0}) :=
  roundTrip_ne_ret (TwoReads.context 0) () (r := cell2 0 1) ⟨1, by decide, rfl⟩
    (fun h => (by decide : (1 : ℕ) ∉ ({0} : Finset ℕ)) (h (mem_supp_cell2 0 1)))
