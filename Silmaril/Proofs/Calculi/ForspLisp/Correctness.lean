module

public import Silmaril.Calculi.ForspLisp.Spec
public import Silmaril.Proofs.Calculi.ForspLisp.Execution

/-! # Bounded and finite observations -/

public section
namespace Silmaril.Calculi.ForspLisp.Proofs
open Host

variable {p : Profile} {n m : Nat} {s t : State} {c : Config}

theorem sufficient
    (h : ∃ i ≤ budget n, Forsp.Runs rules (Forsp.graph (handler p)) i c (output s))
    (hm : budget n ≤ m) : Forsp.run rules (handler p) m c = output s := by
  obtain ⟨i, hi, h⟩ := h
  exact (Forsp.run_terminal_iff (r := output s) trivial).mp ⟨i, Nat.le_trans hi hm, h⟩

theorem observesIff
    (h : ∃ i ≤ budget n, Forsp.Runs rules (Forsp.graph (handler p)) i c (output s)) :
    Observes p c t ↔ s = t := by
  obtain ⟨i, _, h⟩ := h
  constructor
  · rintro ⟨j, ρ, ht⟩
    have eq := (h.terminal_unique trivial ht trivial).2
    exact Option.some.inj (congrArg observe eq)
  · rintro rfl
    exact ⟨i, _, h⟩

theorem observesRun : Observes p c t ↔ ∃ m, observe (Forsp.run rules (handler p) m c) = some t := by
  constructor
  · rintro ⟨i, ρ, h⟩
    refine ⟨i, ?_⟩
    rw [Forsp.run_iff.mp ⟨i, Nat.le_refl i, h, .inl rfl⟩]
    rfl
  · rintro ⟨m, h⟩
    obtain ⟨i, _, hi, _⟩ := Forsp.run_iff.mpr (rfl : Forsp.run rules (handler p) m c = _)
    generalize Forsp.run rules (handler p) m c = r at hi h
    unfold observe at h
    split at h
    · cases h
      subst_vars
      exact ⟨i, _, hi⟩
    · cases h

theorem terminal (h : s.terminal = true) : run p n s = s := by
  cases n <;> simp [run, h]

theorem runAdd (p : Profile) (n m : Nat) (s : State) :
    run p (n + m) s = run p m (run p n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    split
    · exact (terminal ‹_›).symm
    · exact ih _

theorem reachesIff : Reaches p s t ↔ ∃ n, run p n s = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | next live _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp [run, live, hn]⟩
  · rintro ⟨n, rfl⟩
    induction n generalizing s with
    | zero => exact .refl s
    | succ n ih =>
      rw [run]
      split
      · exact .refl s
      · exact .next (by simp_all) ih

end Silmaril.Calculi.ForspLisp.Proofs
