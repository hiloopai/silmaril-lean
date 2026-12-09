module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Equations.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Thms
public import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.SetModel

/-! # Proofs: a strict native refinement in the LetCase syntactic category -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.CoinExample

open CategoryTheory
open LetIter.Semantics.Categorical.Ordered.SetModel
open LetIter.Semantics.Categorical (envObj)

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Empty))
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem caseFlip_substClosed_proof : SubstClosed false caseFlip := by
  intro n m β β' a b A σ _ h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem inl_le_flip_proof : (order false caseFlip U V2).le inlHom flipHom :=
  .primitive (Or.inl ⟨rfl, rfl, rfl⟩) (.inl .unit) (.op .unit)

theorem not_flip_le_inl_proof : ¬ (order false caseFlip U V2).le flipHom inlHom := by
  intro h
  have hr : LocallyNameless.Refinement false Γ₀ (theory caseFlip) (.snoc .nil Silmaril.unit)
      (.op .flip .unit) (.inl .unit) C2 := h
  let dI : LocallyNameless.Derivation Coin Γ₀ (.snoc .nil Silmaril.unit) (.inl .unit) C2 := .inl .unit
  let dF : LocallyNameless.Derivation Coin Γ₀ (.snoc .nil Silmaril.unit) (.op .flip .unit) C2 :=
    .op .unit
  have coh : LetCase.Semantics.Categorical.TypingCoherent JS MS Empty Coin := fun d d' => by
    rw [← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS d,
      ← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS d']
    exact coinCoherent _ _
  have le := LetCase.Semantics.Categorical.denote_le_of_refinement JS MS
    (LetCase.Semantics.Categorical.Embedded.freydLaws_of_laws setLaws) coh
    (fun _ _ => ⟨rfl, rfl⟩) (fun f hf => by cases f; cases hf) (R := caseFlip)
    (fun r dx dy => by
      obtain ⟨rfl, rfl, rfl⟩ := r
      rw [← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS dx,
        ← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS dy]
      exact flipRel_sound ⟨rfl, rfl, rfl⟩ _ _) hr dF dI
  rw [← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS dF,
    ← LetCase.Semantics.Categorical.Embedded.denote_derivation JS MS dI] at le
  let p : (envObj MS Γ₀ (.snoc .nil Silmaril.unit) : Type) := (PUnit.unit, (PUnit.unit, PUnit.unit))
  have h' := le p
  have eF := run_flip (Morphism.CaseIter.derivation dF) p
  have eI := run_inl_unit (Morphism.CaseIter.derivation dI) p
  have m1 := (Set.ext_iff.1 eF (Sum.inr PUnit.unit)).2 (Or.inr rfl)
  have m2 := (Set.ext_iff.1 eI (Sum.inr PUnit.unit)).1 (h' m1)
  exact Sum.inr_ne_inl (Set.mem_singleton_iff.1 m2)

end Silmaril.Isotope.LetCase.Syntactic.CoinExample
