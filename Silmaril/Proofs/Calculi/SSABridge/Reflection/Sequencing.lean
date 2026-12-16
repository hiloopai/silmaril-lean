module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Lift

/-! # Sequencing and commuting conversions in the source theory -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {T : Ty S.Base}
  {a b : Tm Empty (Op S) Γ.length}

theorem sequencing (h : SequencingAxiom false a b) (ha : HasType (Op S) .nil (context Γ) a T) :
    Lift Γ a b (sourceType T) := by
  cases h with
  | @bindOp f a c =>
    cases ha with
    | let₁ hd hc =>
      cases hd with
      | op he =>
        cases f with
        | pure p =>
          obtain ⟨x, rfl⟩ := (toIter_image (A := S.psrc p) _).mpr he
          obtain ⟨y, rfl⟩ := rep (Γ := S.ptrg p :: Γ) hc
          refine lift_of ((SSA.Eqv.let_congr (.pop_bind p x) (.refl y)).trans (.let_assoc _ _ _)) rfl ?_
          simp only [toIter, toIter_wk₁, index]
        | imp f =>
          obtain ⟨x, rfl⟩ := (toIter_image (A := S.esrc f) _).mpr he
          obtain ⟨y, rfl⟩ := rep (Γ := S.etrg f :: Γ) hc
          refine lift_of ((SSA.Eqv.let_congr (.eop_bind f x) (.refl y)).trans (.let_assoc _ _ _)) rfl ?_
          simp only [toIter, toIter_wk₁, index]
  | bindLet =>
    cases ha with
    | let₁ hd hc =>
      cases hd with
      | let₁ hx hy =>
        obtain ⟨x, rfl⟩ := rep hx
        obtain ⟨y, rfl⟩ := rep₁ hy
        obtain ⟨z, rfl⟩ := rep₁ hc
        exact lift_of (.let_assoc x y z) rfl (by simp only [toIter, toIter_wk₁])
  | bindLetPair =>
    cases ha with
    | let₁ hd hc =>
      cases hd with
      | let₂ hx hy =>
        obtain ⟨x, rfl⟩ := rep hx
        obtain ⟨y, rfl⟩ := rep₂ hy
        obtain ⟨z, rfl⟩ := rep₁ hc
        exact lift_of (.let_pair_assoc x y z) rfl (by simp only [toIter, toIter_wk₁₂]; rfl)
  | bindLetCase =>
    cases ha with
    | let₁ hd hc =>
      cases hd with
      | case hx hl hr =>
        obtain ⟨x, rfl⟩ := rep hx
        obtain ⟨l, rfl⟩ := rep₁ hl
        obtain ⟨r, rfl⟩ := rep₁ hr
        obtain ⟨z, rfl⟩ := rep₁ hc
        exact lift_of (.let_case x l r z) rfl (by simp only [toIter, toIter_wk₁]; rfl)
  | bindPair =>
    cases ha with
    | let₂ hx hy =>
      obtain ⟨x, rfl⟩ := rep hx
      obtain ⟨y, rfl⟩ := rep₂ hy
      exact lift_of (.letpair_bind x y) rfl (by simp only [toIter, index, toIter_wk₂]; rfl)
  | bindCase =>
    cases ha with
    | case hx hl hr =>
      obtain ⟨x, rfl⟩ := rep hx
      obtain ⟨l, rfl⟩ := rep₁ hl
      obtain ⟨r, rfl⟩ := rep₁ hr
      exact lift_of (.case_bind x l r) rfl (by simp only [toIter, index, toIter_wk₁]; rfl)

end Silmaril.Calculi.SSABridge.Proofs.Reflection
