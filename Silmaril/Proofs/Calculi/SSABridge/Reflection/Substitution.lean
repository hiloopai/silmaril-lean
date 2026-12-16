module

public import Silmaril.Calculi.SSABridge.Image.Thms

/-! # Read back positional contexts and simultaneous pure substitutions -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope.LetIter.LocallyNameless

theorem context_surjective {S : SSA.Sig} :
    Function.Surjective (fun Γ : SSA.Ctx S => (⟨Γ.length, context Γ⟩ : Σ n, Isotope.BoundCtx (Ty S.Base) n)) := by
  rintro ⟨_, β⟩
  induction β with
  | nil => exact ⟨[], rfl⟩
  | snoc β T ih =>
    obtain ⟨Γ, h⟩ := ih
    cases h
    exact ⟨sourceType T :: Γ, by simp [context]⟩

theorem substitution_image {S : SSA.Sig} {Γ Δ : SSA.Ctx S}
    (θ : Fin Γ.length → Tm Empty (Op S) Δ.length) :
    (∃ σ : SSA.Subst Γ Δ, substitution σ = θ) ↔
      PureTypedSubst false .nil (context Γ) (context Δ) θ := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact substitution_typed σ
  · intro h
    have rep {A : S.Ty} (x : SSA.Var Γ A) :
        ∃ v : SSA.Tm S .pure Δ A, toIter v = θ (index x) := by
      apply (toIter_image_pure _).mpr
      exact ⟨(lookup_index x) ▸ h.typed (index x), h.pure (index x)⟩
    let σ : SSA.Subst Γ Δ := fun _ x => (rep x).choose
    refine ⟨σ, funext fun i => ?_⟩
    obtain ⟨_, x, rfl⟩ := index_surjective i
    exact (substitution_index σ x).trans (rep x).choose_spec

end Silmaril.Calculi.SSABridge.Proofs.Reflection
