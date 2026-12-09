module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # The native copairing term -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

/-- The copairing term `x : X + Y ⊢ case x f g`. -/
abbrev descTm (f g : Tm Empty Φ 1) : Tm Empty Φ 1 :=
  .case (.bv 0) (Tm.underBinder f) (Tm.underBinder g)

theorem descTm_hasType {X Y Z : τ} {f g : Tm Empty Φ 1}
    (hf : HasType Φ (Ctx.nil : Ctx Empty τ) (.snoc .nil X) f Z)
    (hg : HasType Φ (Ctx.nil : Ctx Empty τ) (.snoc .nil Y) g Z) :
    HasType Φ (Ctx.nil : Ctx Empty τ) (.snoc .nil (coprod X Y)) (descTm f g) Z :=
  .case .bv (HasType.underBinder hf) (HasType.underBinder hg)

end Silmaril.Isotope.LetCase.Syntactic
