module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Whisker.Defs

/-! # Native distributor terms

`distTm : (X × Y) + (X × Z) ⟶ X × (Y + Z)` is the copairing of the two
whiskered injections, `case x (let₂ x₀ (pair x₁ (inl x₀))) …`, written with the
native whiskering. `distInvTm : X × (Y + Z) ⟶ (X × Y) + (X × Z)` destructures,
cases on the sum, and re-pairs inside the matching injection:
`let₂ x (case x₀ (inl (pair x₂ x₀)) (inr (pair x₂ x₀)))`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev distTm : Tm Empty Φ 1 := descTm (leftTm (.inl (.bv 0))) (leftTm (.inr (.bv 0)))

abbrev distInvTm : Tm Empty Φ 1 :=
  .let₂ (.bv 0) (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))

theorem distTm_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (coprod (product X Y) (product X Z))) (distTm (Φ := Φ))
      (product X (coprod Y Z)) :=
  descTm_hasType (leftTm_hasType (.inl .bv)) (leftTm_hasType (.inr .bv))

theorem distInvTm_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X (coprod Y Z))) (distInvTm (Φ := Φ))
      (coprod (product X Y) (product X Z)) :=
  .let₂ .bv (.case .bv (.inl (.pair (.bv (ι := 2)) .bv)) (.inr (.pair (.bv (ι := 2)) .bv)))

end Silmaril.Isotope.LetCase.Syntactic
