module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Defs

/-! # The ambient quotient of named LetIter terms

Two terms in the free context `Γ` are ambiently related when their closings
have equal classes in the empty-free-context quotient at the full closed
context `closedCtx Γ β`. Every slot of `Γ` is kept there as a bound variable,
including slots that no name reaches. The relation is the existing
abort-sequencing relation on closed terms, pulled back along `closeTerm`. It
is a separate setoid; `Named.setoid` is unchanged.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

universe w

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν]
  (pe : ε) (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) (A : τ) (e : ε)

/-- Relate terms whose closings have equal closed classes. -/
def ambientSetoid : Setoid (Term Φ Γ β A e) where
  r a b := CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b)
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Classes of the ambient relation. -/
abbrev AmbientClass : Type w :=
  Quotient (ambientSetoid (Φ := Φ) pe Γ β A e)

variable {Γ β A e}

/-- Form the ambient class of a term. -/
abbrev ofTermAmbient (a : Term Φ Γ β A e) : AmbientClass (Φ := Φ) pe Γ β A e :=
  Quotient.mk _ a

/-- Every named class determines an ambient class. -/
def toAmbient : Class (Φ := Φ) pe Γ β A e → AmbientClass (Φ := Φ) pe Γ β A e :=
  Quotient.map id fun _ _ h => congrArg (closeClass pe) (Quotient.sound h)

/-- An ambient class is a closed class at the full closed context. -/
def ambientClose :
    AmbientClass (Φ := Φ) pe Γ β A e → CategoricalEquations.Class (Φ := Φ) pe (closedCtx Γ β) A e :=
  Quotient.lift (fun a => CategoricalEquations.ofTerm pe (closeTerm a)) fun _ _ h => h

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
