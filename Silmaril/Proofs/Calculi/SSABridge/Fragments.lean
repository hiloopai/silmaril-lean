module

public import Silmaril.Calculi.SSABridge.Fragments.Defs
public import Silmaril.Calculi.SSABridge.Image.Thms

/-! Pure terms in the native case grammar. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope.Morphism
open Isotope.LetCase.LocallyNameless

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty}

theorem embed_toCase (v : SSA.Tm S .pure Γ A) : CaseIter.embed (toCase v) = toIter v := by
  induction Γ, A, v using SSA.Tm.up.induct <;> simp only [CaseIter.embed, toCase, toIter, *]

theorem toCase_typed (v : SSA.Tm S .pure Γ A) :
    HasType (Op S) .nil (context Γ) (toCase v) (typeCode A) := by
  induction Γ, A, v using SSA.Tm.up.induct <;> simp only [toCase]
  · rw [← lookup_index]
    exact .bv
  · exact .op (f := Op.pure _) (by assumption)
  · exact .let₁ (by assumption) (by assumption)
  · exact .unit
  · exact .pair (by assumption) (by assumption)
  · exact .let₂ (by assumption) (by assumption)
  · exact .inl (by assumption)
  · exact .inr (by assumption)
  · exact .case (by assumption) (by assumption) (by assumption)
  · exact .abort (by assumption)

theorem toCase_pure (v : SSA.Tm S .pure Γ A) : Pure false (toCase v) := by
  induction Γ, A, v using SSA.Tm.up.induct <;> simp only [toCase] <;>
    constructor <;> first | assumption | rfl

theorem toCase_image (t : Tm Empty (Op S) Γ.length) :
    (∃ v : SSA.Tm S .pure Γ A, toCase v = t) ↔
      HasType (Op S) .nil (context Γ) t (typeCode A) ∧ Pure false t := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨toCase_typed v, toCase_pure v⟩
  · rintro ⟨d, hp⟩
    obtain ⟨v, hv⟩ := (toIter_image_pure _).2 ⟨CaseIter.embed_hasType d, CaseIter.embed_pure hp⟩
    exact ⟨v, CaseIter.embed_injective ((embed_toCase v).trans hv)⟩

theorem toCase_subst (v : SSA.Tm S .pure Γ A) (σ : SSA.Subst Γ Δ) :
    toCase (v.subst σ) = (toCase v).bsubst (caseSubst σ) := by
  apply CaseIter.embed_injective
  rw [CaseIter.embed_bsubst, embed_toCase, embed_toCase, toIter_subst]
  apply Isotope.LetIter.LocallyNameless.Tm.bsubst_congr
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  simp only [substitution_index, caseSubst, slots_index, embed_toCase]

end Silmaril.Calculi.SSABridge.Proofs
