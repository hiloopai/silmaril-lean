module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Defs

/-! # Exact LetCase typing included in LetIter

`embedD` maps an exact LetCase derivation to an exact LetIter derivation of
the embedded term (`Morphism.CaseIter.embed`), constructor by constructor.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Iter

universe u w

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {ν : Type w} [DecidableEq ν] {Γ : Isotope.Ctx ν τ}

/-- Include an exact LetCase derivation into LetIter. -/
def embedD : {n : Nat} → {β : BoundCtx τ n} → {t : LetCase.LocallyNameless.Tm ν Φ n} → {A : τ} →
    LetCase.LocallyNameless.Derivation Φ Γ β t A →
      LetIter.LocallyNameless.Derivation Φ Γ β (Morphism.CaseIter.embed t) A
  | _, _, _, _, .fv h => .fv h
  | _, _, _, _, .bv => .bv
  | _, _, _, _, .op h => .op (embedD h)
  | _, _, _, _, .let₁ h k => .let₁ (embedD h) (embedD k)
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .pair h k => .pair (embedD h) (embedD k)
  | _, _, _, _, .let₂ h k => .let₂ (embedD h) (embedD k)
  | _, _, _, _, .inl h => .inl (embedD h)
  | _, _, _, _, .inr h => .inr (embedD h)
  | _, _, _, _, .case h l r => .case (embedD h) (embedD l) (embedD r)
  | _, _, _, _, .abort h => .abort (embedD h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Iter
