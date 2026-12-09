module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Thms

/-! # Proofs: a strict refinement in the syntactic ordered model -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedExample

open CategoryTheory
open Silmaril.Isotope.LetIter.LocallyNameless (Derivation)
open LetIter.Semantics.Categorical.Ordered.SetModel

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Empty))
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem flipRel_substClosed_proof : SubstClosed false flipRel := by
  intro n m β β' a b A σ _ h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem inl_le_flip_proof (dInl : Derivation Coin Γ₀ .nil (.inl .unit) C2)
    (dFlip : Derivation Coin Γ₀ .nil (.op .flip .unit) C2) :
    (repairedOrder false flipRel _ _).le (repairedDenoteInSyntax false dInl)
      (repairedDenoteInSyntax false dFlip) :=
  repairedPrimitive_sound false flipRel_substClosed_proof ⟨rfl, rfl, rfl⟩ dInl dFlip

theorem not_flip_le_inl_proof (dInl : Derivation Coin Γ₀ .nil (.inl .unit) C2)
    (dFlip : Derivation Coin Γ₀ .nil (.op .flip .unit) C2) :
    ¬ (repairedOrder false flipRel _ _).le (repairedDenoteInSyntax false dFlip)
      (repairedDenoteInSyntax false dInl) := by
  intro h
  have hr := (repairedDenoteInSyntax_le_iff false flipRel_substClosed_proof dFlip dInl).1 h
  have v : Ordered.OrderedLocallySmallValidity false flipRel dFlip dInl :=
    Ordered.orderedValidity_of_refinement false (R := flipRel) hr dFlip dInl
  exact flip_not_le dInl dFlip (v JS MS setHomPreorder setLaws coinCoherent
    (fun _ _ => ⟨rfl, rfl⟩) (fun f hf => by cases f; cases hf)
    (fun h dx dy => flipRel_sound h dx dy))

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedExample
