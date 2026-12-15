module

public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.Calculi.SSABridge.Values.Defs

/-! Reconstruct pure λSSA expressions via LetCase. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope Isotope.Morphism

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty}

theorem toExpr_image (t : LambdaSSA.Tm (Op S)) :
    (∃ v : SSA.Tm S .pure Γ A, toExpr v = t) ↔
      t.HasType (context Γ).toList (typeCode A) ∧ t.Pure false := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨CaseSSA.erase_hasType (toCase_typed v), CaseSSA.erase_pure (toCase_pure v)⟩
  · rintro ⟨ht, hp⟩
    have hs : t.Scoped Γ.length := by simpa using ht.scoped
    obtain ⟨v, hv⟩ := (toCase_image (CaseSSA.ofScoped t hs)).2
      ⟨(CaseSSA.ofScoped_hasType_iff hs).2 ht, (CaseSSA.ofScoped_pure_iff hs).2 hp⟩
    exact ⟨v, by rw [toExpr, hv, CaseSSA.erase_ofScoped]⟩

theorem toExpr_subst (v : SSA.Tm S .pure Γ A) (σ : SSA.Subst Γ Δ)
    (θ : Nat → LambdaSSA.Tm (Op S))
    (h : ∀ ⦃B : S.Ty⦄ (x : SSA.Var Γ B), toExpr (σ x) = θ (index x).val) :
    toExpr (v.subst σ) = (toExpr v).subst θ := by
  rw [toExpr, toCase_subst]
  apply CaseSSA.erase_bsubst
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  rw [caseSubst, slots_index]
  exact h x

end Silmaril.Calculi.SSABridge.Proofs
