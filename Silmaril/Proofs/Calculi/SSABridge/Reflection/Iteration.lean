module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Lift

/-! # Fixed point, naturality, codiagonal and strict seed evaluation -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {T : Ty S.Base}
  {a b : Tm Empty (Op S) Γ.length}

private theorem newest {n : Nat} {β : BoundCtx (Ty S.Base) n} {X Y : Ty S.Base}
    (h : HasType (Op S) .nil (β.snoc X) (.bv 0 : Tm Empty _ _) Y) : X = Y := by
  cases h
  rfl

theorem iteration (h : IterationAxiom false a b)
    (ha : HasType (Op S) .nil (context Γ) a T) (hb : HasType (Op S) .nil (context Γ) b T) :
    Lift Γ a b (sourceType T) := by
  cases h with
  | fixpoint =>
    cases ha with
    | iter hi hs =>
      obtain ⟨x, rfl⟩ := rep hi
      obtain ⟨s, rfl⟩ := rep₁ hs
      exact lift_of (.iter_beta x s) rfl (by simp only [toIter, index]; erw [toIter_wk₁₂ s]; rfl)
  | naturality =>
    cases ha with
    | let₁ hd hc =>
      cases hd with
      | iter hi hs =>
        obtain ⟨x, rfl⟩ := rep hi
        obtain ⟨s, rfl⟩ := rep₁ hs
        obtain ⟨y, rfl⟩ := rep₁ hc
        exact lift_of (.let_iter x s y) rfl (by simp only [toIter, index, toIter_wk₁]; rfl)
  | codiagonal =>
    -- The flattened body exposes the two summand types without inverting a weakening.
    cases hb with
    | iter hi hs =>
      cases hs with
      | case he hl hr =>
        cases (newest hl)
        cases hr with
        | inr hz =>
          cases (newest hz)
          obtain ⟨x, rfl⟩ := rep hi
          obtain ⟨s, rfl⟩ := rep₁ he
          exact lift_of (.codiag x s) (by simp only [toIter, index]; erw [toIter_wk₁ s]) rfl
  | iterBind =>
    cases ha with
    | iter hi hs =>
      obtain ⟨x, rfl⟩ := rep hi
      obtain ⟨s, rfl⟩ := rep₁ hs
      exact lift_of (.iter_bind x s) rfl (by simp only [toIter, index]; erw [toIter_wk₁ s])

end Silmaril.Calculi.SSABridge.Proofs.Reflection
