module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Defs

/-! # Pure substitution closure of a primitive refinement theory

`substClosure pe R` relates `σ a` and `σ b` whenever `R` relates exactly typed
`a` and `b`, and `σ` is a pure typed substitution. It is the least
substitution-closed theory containing the typed part of `R`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open Silmaril.Isotope.LetIter.LocallyNameless (HasType PureTypedSubst Tm TypedRelation)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

/-- Pure typed substitution instances of typed primitive refinements. -/
def substClosure (pe : ε) (R : TypedRelation Empty Φ τ) : TypedRelation Empty Φ τ :=
  fun {n} β x y A => ∃ (m : Nat) (β' : BoundCtx τ m) (a b : Tm Empty Φ m) (σ : Fin m → Tm Empty Φ n),
    R β' a b A ∧ HasType Φ (Ctx.nil : Ctx Empty τ) β' a A ∧ HasType Φ (Ctx.nil : Ctx Empty τ) β' b A ∧
      PureTypedSubst pe (Ctx.nil : Ctx Empty τ) β' β σ ∧ x = Tm.bsubst σ a ∧ y = Tm.bsubst σ b

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
