module

public import Silmaril.Calculi.SSABridge.Reflection.Defs

/-! # Surjectivity on endpoints and bijectivity on classes -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open SSABridge.Reflection Isotope.LetIter.LocallyNameless

local instance : EffectIteration Bool := EffectIteration.partiality Bool

variable {S : SSA.Sig} {ε : SSA.Eff} {Γ : SSA.Ctx S} {A : S.Ty}

theorem encode_surjective : Function.Surjective (encode : SSA.Tm S ε Γ A → _) := by
  rintro ⟨t, ht, he⟩
  cases ε with
  | imp =>
    obtain ⟨x, rfl⟩ := (toIter_image _).mpr ht
    exact ⟨x, rfl⟩
  | pure =>
    have hp : Pure false t := pure_of_hasEffect_bot (ε := Bool) (by decide) he
    obtain ⟨x, rfl⟩ := (toIter_image_pure _).mpr ⟨ht, hp⟩
    exact ⟨x, rfl⟩

theorem encodeClass_bijective : Function.Bijective (encodeClass : SourceClass ε Γ A → _) := by
  constructor
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b =>
      intro h
      exact Quotient.sound (related_iff.mp (Quotient.exact h))
  · intro t
    induction t using Quotient.inductionOn with
    | _ t =>
      obtain ⟨x, rfl⟩ := encode_surjective t
      exact ⟨Quotient.mk _ x, rfl⟩

end Silmaril.Calculi.SSABridge.Proofs.Reflection
