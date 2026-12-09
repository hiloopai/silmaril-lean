module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Unitors.Defs

/-! # Native associator terms

`assocTm : (X × Y) × Z ⟶ X × (Y × Z)` destructures twice and re-pairs:
`let₂ x (let₂ x₁ (pair x₁ (pair x₀ x₂)))`. `assocInvTm` is the inverse
reassociation `let₂ x (let₂ x₀ (pair (pair x₃ x₁) x₀))`. Both are pure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev assocTm : Tm Empty Φ 1 :=
  .let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))

abbrev assocInvTm : Tm Empty Φ 1 :=
  .let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))

theorem assocTm_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product (product X Y) Z)) (assocTm (Φ := Φ))
      (product X (product Y Z)) :=
  .let₂ .bv (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))

theorem assocInvTm_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X (product Y Z))) (assocInvTm (Φ := Φ))
      (product (product X Y) Z) :=
  .let₂ .bv (.let₂ .bv (.pair (.pair (.bv (ι := 3)) (.bv (ι := 1))) .bv))

end Silmaril.Isotope.LetCase.Syntactic
