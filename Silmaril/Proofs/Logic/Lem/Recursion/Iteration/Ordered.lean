module

public import Silmaril.Logic.Lem.Recursion.Iteration.Ordered.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Loop.Grows.Proofs
open Semantics.Domain
variable {α : Type} {D : Type*} [SemilatticeSup D] {L : Loop α} {v : α → D} {f : D → D}
    (h : L.Grows v f) {x y : α}
include h

theorem wellFounded (w : WellFounded (fun a b : D => b < a)) : WellFounded L.Follows := by
  refine Subrelation.wf ?_ (InvImage.wf v w)
  rintro _ x ⟨no, rfl⟩
  change v x < v (L.next x)
  rw [h.update x no]
  refine lt_of_le_not_ge le_sup_right fun bad => ?_
  have yes := (h.test x).mpr (le_sup_left.trans bad)
  rw [no] at yes
  cases yes

theorem bounds (mono : Monotone f) (x : α) (j : Nat) :
    v x ≤ v (L.bounded j x) ∧ ∀ z, v x ≤ z → f z ≤ z → v (L.bounded j x) ≤ z := by
  induction j generalizing x with
  | zero => exact ⟨le_rfl, fun _ hx _ => hx⟩
  | succ j ih =>
    cases e : L.stop x
    · simp only [bounded, e, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨lo, hi⟩ := ih (L.next x)
      rw [h.update x e] at lo hi
      exact ⟨le_sup_right.trans lo, fun z hx hz => hi z (sup_le ((mono hx).trans hz) hx) hz⟩
    · simp only [bounded, e, ↓reduceIte]
      exact ⟨le_rfl, fun _ hx _ => hx⟩

theorem least (mono : Monotone f) (t : L.Trace x y) :
    IsLeastPrefixedPoint (fun z => f z ⊔ v x) (v y) := by
  obtain ⟨j, rfl, hit⟩ := L.trace_iff.mp t
  obtain ⟨lo, hi⟩ := bounds h mono x j
  exact .of_le (sup_le ((h.test _).mp hit) lo)
    fun z hz => hi z (le_sup_right.trans hz) (le_sup_left.trans hz)

end Silmaril.Logic.Lem.Recursion.Iteration.Loop.Grows.Proofs
