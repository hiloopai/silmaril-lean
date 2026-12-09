module

public import Silmaril.Machine.TypedRegister.Access.Defs

public section

namespace Silmaril.Proofs.Machine.TypedRegister.Access

open Silmaril.Machine.TypedRegister Access

variable {I A α : Type} (Γ : Context I A) (V : A → Type) [DecidableEq I]
variable {R W : I → Prop}

theorem execute_frame (p : Program Γ V R W α) (s : Γ.State V) (j : I) (hj : ¬ W j) :
    (execute Γ V p s).2 j = s j := by
  induction p generalizing s with
  | ret => rfl
  | request c k ih =>
    obtain ⟨⟨i, op⟩, hi⟩ := c
    cases op with
    | read => exact ih (s i) s
    | write x =>
      have h : j ≠ i := fun e => hj (e.symm ▸ (show W i from hi))
      exact (ih () (Function.update s i x)).trans (Function.update_of_ne h x s)

theorem execute_agree (p : Program Γ V R W α) (s t : Γ.State V)
    (h : ∀ i, R i → s i = t i) :
    (execute Γ V p s).1 = (execute Γ V p t).1 ∧
      ∀ i, R i → (execute Γ V p s).2 i = (execute Γ V p t).2 i := by
  induction p generalizing s t with
  | ret => exact ⟨rfl, h⟩
  | request c k ih =>
    obtain ⟨⟨i, op⟩, hi⟩ := c
    cases op with
    | read =>
      change (execute Γ V (k (s i)) s).1 = (execute Γ V (k (t i)) t).1 ∧
        ∀ j, R j → (execute Γ V (k (s i)) s).2 j = (execute Γ V (k (t i)) t).2 j
      rw [h i hi]
      exact ih (t i) s t h
    | write x =>
      apply ih () (Function.update s i x) (Function.update t i x)
      intro j hj
      by_cases e : j = i
      · subst j; simp
      · simp [e, h j hj]

end Silmaril.Proofs.Machine.TypedRegister.Access
