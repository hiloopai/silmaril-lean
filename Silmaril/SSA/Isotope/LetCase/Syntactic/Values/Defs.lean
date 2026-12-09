module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Native projection terms

`fstTm : X × Y ⟶ X` is `let₂ x x₁` and `sndTm : X × Y ⟶ Y` is `let₂ x x₀`. Both
are pure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev fstTm : Tm Empty Φ 1 := .let₂ (.bv 0) (.bv 1)

abbrev sndTm : Tm Empty Φ 1 := .let₂ (.bv 0) (.bv 0)

theorem fstTm_hasType {X Y : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X Y)) (fstTm (Φ := Φ)) X :=
  .let₂ .bv (.bv (ι := 1))

theorem sndTm_hasType {X Y : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X Y)) (sndTm (Φ := Φ)) Y :=
  .let₂ .bv .bv

theorem fstTm_pure {ε : Type} [HasEff Φ ε] (pe : ε) : Pure pe (fstTm (Φ := Φ)) := .let₂ .bv .bv

theorem sndTm_pure {ε : Type} [HasEff Φ ε] (pe : ε) : Pure pe (sndTm (Φ := Φ)) := .let₂ .bv .bv

end Silmaril.Isotope.LetCase.Syntactic
