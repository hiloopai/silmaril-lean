module

public import Silmaril.Logic.Isabelle.Logics.LK0.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0

open Silmaril.Logic.Isabelle.Logics.LK0

variable {F : Type} {o : Ops F} {v : F → Prop}

private theorem some_append (a b : List F) :
    (∃ p ∈ a ++ b, v p) ↔ (∃ p ∈ a, v p) ∨ (∃ p ∈ b, v p) := by
  simp only [List.mem_append, or_and_right, exists_or]

private theorem some_cons (a : F) (b : List F) :
    (∃ p ∈ a :: b, v p) ↔ v a ∨ (∃ p ∈ b, v p) := by simp

theorem step_sound (hv : ClassicalValuation o v) {r ps c}
    (h : Step o r ps c) (hp : ∀ s ∈ ps, Holds v s) : Holds v c := by
  classical
  cases h <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      Holds, List.forall_mem_append, some_append, some_cons, false_and, exists_false,
      or_false, hv.bot, hv.neg, hv.conj, hv.disj, hv.imp] at hp ⊢ <;> grind only

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0
