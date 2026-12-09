module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Associator.Defs

/-! # Native swap term

`swapTm : X × Y ⟶ Y × X` destructures once and re-pairs in the other order:
`let₂ x (pair x₀ x₁)`. It is pure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev swapTm : Tm Empty Φ 1 := .let₂ (.bv 0) (.pair (.bv 0) (.bv 1))

theorem swapTm_hasType {X Y : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X Y)) (swapTm (Φ := Φ)) (product Y X) :=
  .let₂ .bv (.pair .bv (.bv (ι := 1)))

theorem swapTm_pure {ε : Type} [HasEff Φ ε] (pe : ε) : Pure pe (swapTm (Φ := Φ)) :=
  .let₂ .bv (.pair .bv .bv)

end Silmaril.Isotope.LetCase.Syntactic
