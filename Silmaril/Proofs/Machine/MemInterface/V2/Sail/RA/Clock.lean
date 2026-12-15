module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Defs

/-!
Assign timestamps to occurrences in a finite, drained FIFO execution.
Going backwards, undo a flush by restoring its numbered head. Undo an
enqueue by removing the last entry and reading off its future flush number.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open Silmaril.X86.MemoryModel.Tso Simulation

variable {T : Type} [DecidableEq T]

private theorem prepend_valid {k : Nat} {b : Buffers T} (h : Valid (k + 1) b)
    (t : T) (p : Nat × List Byte) :
    Valid k (Function.update b t (⟨k + 1, p⟩ :: b t)) := by
  constructor
  · intro j
    obtain ⟨lt, ord⟩ := h.ordered j
    have less : ∀ w ∈ b j, k < w.time := fun w hw => (Nat.lt_succ_self k).trans (lt w hw)
    by_cases eq : j = t
    · subst j
      simp only [Function.update_self, Ordered, List.forall_mem_cons, List.pairwise_cons]
      exact ⟨⟨Nat.lt_succ_self k, less⟩, lt, ord⟩
    · rw [Function.update_of_ne eq]
      exact ⟨less, ord⟩
  · intro i j ne w hw v hv
    by_cases hi : i = t
    · subst i
      rw [Function.update_of_ne (Ne.symm ne)] at hv
      rw [Function.update_self, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ((h.ordered j).1 v hv).ne
      · exact h.apart _ _ ne _ hw _ hv
    · rw [Function.update_of_ne hi] at hw
      by_cases hj : j = t
      · subst j
        rw [Function.update_self, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ((h.ordered i).1 w hw).ne'
        · exact h.apart _ _ ne _ hw _ hv
      · rw [Function.update_of_ne hj] at hv
        exact h.apart _ _ ne _ hw _ hv

theorem undo_flush {k : Nat} {b : Buffers T} (s : XState T) (t : T)
    (a : Nat) (bs : List Byte) (rest : List (Nat × List Byte))
    (eq : s.buffer t = (a, bs) :: rest)
    (fit : Fits (k + 1) b ⟨writeMem s.memory a bs, Function.update s.buffer t rest⟩) :
    Fits k (Function.update b t (⟨k + 1, (a, bs)⟩ :: b t)) s := by
  obtain ⟨er, ok⟩ := fit
  refine ⟨?_, prepend_valid ok t (a, bs)⟩
  have buf := congrArg XState.buffer er
  change (fun j => (b j).map Slot.entry) = Function.update s.buffer t rest at buf
  unfold erase
  congr 1
  funext j
  have hj := congrFun buf j
  by_cases ht : j = t
  · subst j
    simp only [Function.update_self] at hj
    simp [eq, hj]
  · simpa [ht] using hj

theorem undo_store {k : Nat} {b : Buffers T} (s : XState T) (t : T)
    (a : Nat) (bs : List Byte) (fit : Fits k b (enqueue s t a bs)) :
    ∃ c w, Fits k c s ∧ w.entry = (a, bs) ∧ Function.update c t (c t ++ [w]) = b ∧
      k < w.time ∧ (∀ v ∈ c t, v.time < w.time) ∧ (∀ j v, v ∈ c j → v.time ≠ w.time) := by
  obtain ⟨er, ok⟩ := fit
  have buf := congrArg XState.buffer er
  change (fun j => (b j).map Slot.entry) = Function.update s.buffer t (s.buffer t ++ [(a, bs)]) at buf
  have ht : (b t).map Slot.entry = s.buffer t ++ [(a, bs)] := by simpa using congrFun buf t
  obtain ⟨rest, ws, eq, old, hw⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨w, rfl, entry⟩ := List.map_eq_singleton_iff.mp hw
  let c := Function.update b t rest
  have back : Function.update c t (c t ++ [w]) = b := by
    simp [c, ← eq]
  have sub (j : T) (v : Slot) (hv : v ∈ c j) : v ∈ b j := by
    by_cases h : j = t
    · subst j
      simp only [c, Function.update_self] at hv
      simp [eq, hv]
    · simpa [c, h] using hv
  have present : w ∈ b t := by simp [eq]
  have ord := (ok.ordered t).2
  rw [eq, List.pairwise_append] at ord
  have last : ∀ v ∈ c t, v.time < w.time := by
    simp only [c, Function.update_self]
    exact fun v hv => ord.2.2 v hv w (by simp)
  have free (j : T) (v : Slot) (hv : v ∈ c j) : v.time ≠ w.time := by
    by_cases h : j = t
    · subst j
      exact (last v hv).ne
    · exact ok.apart j t h v (sub j v hv) w present
  refine ⟨c, w, ⟨?_, ?_⟩, entry, back, (ok.ordered t).1 w present, last, free⟩
  · unfold erase
    congr 1
    funext j
    by_cases h : j = t
    · simpa [h, c] using old
    · simpa [h, c] using congrFun buf j
  · constructor
    · intro j
      refine ⟨fun v hv => (ok.ordered j).1 v (sub j v hv), ?_⟩
      by_cases h : j = t
      · simpa [h, c] using ord.1
      · simpa [h, c] using (ok.ordered j).2
    · exact fun i j ne v hv z hz => ok.apart i j ne v (sub i v hv) z (sub j z hz)

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
