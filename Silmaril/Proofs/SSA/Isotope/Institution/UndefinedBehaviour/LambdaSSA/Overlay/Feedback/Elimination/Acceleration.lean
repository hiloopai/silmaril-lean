module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Thms

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback

open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Shape.Category.FiniteIteration (close_infinite_of_singleton)

universe u v w x

variable {κ : Type u} {R L : List (Ty κ)} {α : Type v} {σ : Type w}

abbrev Branch (run : Feedback.Run R L α σ) (source target : Feedback.Point R.length α σ) : Prop :=
  ∃ i a s, target = .block i a s ∧ run source = WithTop.some {Outcome.ret (Feedback.internal R L i) a s}

theorem close_eq_of_segments {C : Type x}
    (f g : Feedback.Run R L α σ) (point : C → Feedback.Point R.length α σ)
    (step : C → C ⊕ Outcome L.length α σ)
    (left : ∀ c, Feedback.close f (point c) = (step c).elim
      (fun d => Feedback.close f (point d)) (fun o => WithTop.some {o}))
    (right : ∀ c, Feedback.close g (point c) = (step c).elim
      (fun d => Feedback.close g (point d)) (fun o => WithTop.some {o}))
    (leftSegment : ∀ c d, step c = .inl d → Relation.TransGen (Branch f) (point c) (point d))
    (rightSegment : ∀ c d, step c = .inl d → Relation.TransGen (Branch g) (point c) (point d))
    (start : C) :
    Feedback.close f (point start) = Feedback.close g (point start) := by
  classical
  let advance c := (step c).elim id (fun _ => c)
  let path n := (advance^[n]) start
  have next (n : Nat) (continues : ∃ d, step (path n) = .inl d) :
      step (path n) = .inl (path (n + 1)) := by
    obtain ⟨d, h⟩ := continues
    have eq : path (n + 1) = d := by
      change (advance^[n + 1]) start = d
      rw [Function.iterate_succ_apply']
      change (step (path n)).elim id (fun _ => path n) = d
      rw [h]
      rfl
    rw [eq]
    exact h
  by_cases stops : ∃ n, ¬ ∃ d, step (path n) = .inl d
  · let stop := Nat.find stops
    have prior (n : Nat) (before : n < stop) : ∃ d, step (path n) = .inl d := by
      by_contra failed
      exact (Nat.not_le_of_lt before) (Nat.find_min' stops failed)
    have equal (n : Nat) (within : n ≤ stop) :
        Feedback.close f (point (path 0)) = Feedback.close f (point (path n)) ∧
        Feedback.close g (point (path 0)) = Feedback.close g (point (path n)) := by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        obtain ⟨l, r⟩ := ih (Nat.le_of_succ_le within)
        have edge := next n (prior n (Nat.lt_of_succ_le within))
        rw [left (path n), edge] at l
        rw [right (path n), edge] at r
        exact ⟨l, r⟩
    obtain ⟨l, r⟩ := equal stop le_rfl
    change Feedback.close f (point (path 0)) = Feedback.close g (point (path 0))
    rw [l, r, left (path stop), right (path stop)]
    cases edge : step (path stop) with
    | inr o => rfl
    | inl d => exact (Nat.find_spec stops ⟨d, edge⟩).elim
  · have edges (n : Nat) : step (path n) = .inl (path (n + 1)) := by
      apply next
      by_contra failed
      exact stops ⟨n, failed⟩
    have diverges (run : Feedback.Run R L α σ)
        (segment : ∀ c d, step c = .inl d → Relation.TransGen (Branch run) (point c) (point d)) :
        Feedback.close run (point start) = WithTop.some {Outcome.diverge} := by
      obtain ⟨expanded, first, hops⟩ := Feedback.transitive_segments_path (fun n => point (path n))
        (fun n => segment _ _ (edges n))
      exact (congrArg (Feedback.close run) first.symm).trans (close_infinite_of_singleton (R := R) (L := L) (f := run) expanded hops)
    exact (diverges f leftSegment).trans (diverges g rightSegment).symm

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback
