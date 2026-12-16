module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Lift

/-! # Lifting structural equations with independently typed endpoints -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {T : Ty S.Base}
  {a b : Tm Empty (Op S) Γ.length}

private theorem discard_unit (x : SSA.Tm S .imp Γ .unit) : SSA.Eqv (.let_ x .unit) x := by
  have e := SSA.Eqv.unit_eta (.var .z : SSA.Tm S .pure (.unit :: Γ) .unit)
  simp only [SSA.Tm.up] at e
  exact (SSA.Eqv.let_congr (.refl x) e.symm).trans (.let_eta x)

private theorem lift_abort {c : Tm Empty (Op S) (Γ.length + 1)}
    (ha : HasType (Op S) .nil (context Γ) (.let₁ (.abort a) c) T) :
    Lift Γ (.let₁ (.abort a) c) (.abort a) (sourceType T) := by
  cases ha with
  | let₁ hd hc =>
    cases hd with
    | abort he =>
      obtain ⟨x, hx⟩ := rep he
      obtain ⟨y, hy⟩ := rep₁ hc
      exact lift_of (.let_abort x y) (congrArg₂ Tm.let₁ (congrArg Tm.abort hx) hy) (congrArg Tm.abort hx)

theorem structural (h : StructuralAxiom false a b)
    (ha : HasType (Op S) .nil (context Γ) a T) (hb : HasType (Op S) .nil (context Γ) b T) :
    Lift Γ a b (sourceType T) := by
  cases h with
  | letBeta hp =>
    cases ha with
    | let₁ hd hc =>
      obtain ⟨x, hx⟩ := rep hd
      obtain ⟨y, hy⟩ := rep₁ hc
      obtain ⟨v, rfl⟩ := pure_of_toIter x (hx.symm ▸ hp)
      rw [toIter_up] at hx
      exact lift_of (.let_beta v y) (by simp [toIter, toIter_up, hx, hy]) (by rw [toIter_subst₁, hx, hy])
  | letEta =>
    obtain ⟨x, hx⟩ := rep hb
    exact lift_of (.let_eta x) (by simp [toIter, index, hx]) hx
  | unitEta =>
    cases ha with
    | let₁ _ hu =>
      cases hu
      obtain ⟨x, hx⟩ := rep hb
      exact lift_of (discard_unit x) (congrArg (fun t => t.let₁ .unit) hx) hx
  | pairBeta =>
    cases ha with
    | let₂ hd hc =>
      cases hd with
      | pair h₁ h₂ =>
        obtain ⟨x, hx⟩ := rep h₁
        obtain ⟨y, hy⟩ := rep h₂
        obtain ⟨z, hz⟩ := rep₂ hc
        refine lift_of (.pair_beta x y z) ?_ ?_ <;> simp [toIter, toIter_wk, hx, hy, hz]
  | pairEta =>
    cases ha with
    | let₂ _ hc =>
      cases hc
      obtain ⟨x, hx⟩ := rep hb
      exact lift_of (.pair_eta x) (congrArg (fun t => t.let₂ (.pair (.bv 1) (.bv 0))) hx) hx
  | caseBetaL =>
    cases ha with
    | case hd hl hr =>
      cases hd with
      | inl he =>
        obtain ⟨x, hx⟩ := rep he
        obtain ⟨l, h₁⟩ := rep₁ hl
        obtain ⟨r, h₂⟩ := rep₁ hr
        refine lift_of (.case_beta_l x l r) ?_ ?_ <;> simp [toIter, hx, h₁, h₂]
  | caseBetaR =>
    cases ha with
    | case hd hl hr =>
      cases hd with
      | inr he =>
        obtain ⟨x, hx⟩ := rep he
        obtain ⟨l, h₁⟩ := rep₁ hl
        obtain ⟨r, h₂⟩ := rep₁ hr
        refine lift_of (.case_beta_r x l r) ?_ ?_ <;> simp [toIter, hx, h₁, h₂]
  | caseEta =>
    cases ha with
    | case _ hl _ =>
      cases hl
      obtain ⟨x, hx⟩ := rep hb
      exact lift_of (.case_eta x) (congrArg (fun t => t.case (.inl (.bv 0)) (.inr (.bv 0))) hx) hx
  | emptyInitial => exact (lift_abort ha).trans (lift_abort hb).symm

end Silmaril.Calculi.SSABridge.Proofs.Reflection
