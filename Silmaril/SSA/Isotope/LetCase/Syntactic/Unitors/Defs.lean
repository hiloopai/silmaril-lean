module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Whisker.Defs

/-! # Native unitor terms

`unitL = pair () x` inserts a unit on the left, `unitLInv = let₂ x x₀`
removes it. `unitR = pair x ()` and `unitRInv = let₂ x x₁` are the
right-hand versions. All four are pure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev unitL : Tm Empty Φ 1 := .pair .unit (.bv 0)
abbrev unitLInv : Tm Empty Φ 1 := .let₂ (.bv 0) (.bv 0)
abbrev unitR : Tm Empty Φ 1 := .pair (.bv 0) .unit
abbrev unitRInv : Tm Empty Φ 1 := .let₂ (.bv 0) (.bv 1)

theorem unitL_hasType {X : τ} :
    HasType Φ Γ₀ (.snoc .nil X) (unitL (Φ := Φ)) (product unit X) := .pair .unit .bv

theorem unitLInv_hasType {X : τ} :
    HasType Φ Γ₀ (.snoc .nil (product unit X)) (unitLInv (Φ := Φ)) X := .let₂ .bv .bv

theorem unitR_hasType {X : τ} :
    HasType Φ Γ₀ (.snoc .nil X) (unitR (Φ := Φ)) (product X unit) := .pair .bv .unit

theorem unitRInv_hasType {X : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X unit)) (unitRInv (Φ := Φ)) X := .let₂ .bv (.bv (ι := 1))

end Silmaril.Isotope.LetCase.Syntactic
