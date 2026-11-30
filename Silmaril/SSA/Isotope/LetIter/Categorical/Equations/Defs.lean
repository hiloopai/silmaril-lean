module

public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Categorical equations for intrinsically typed LetIter

The default for this interface is the existing abort-sequencing quotient
specialized to small signatures and the empty free context.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {n : Nat} (pe : ε) (β : BoundCtx τ n) (A : τ) (e : ε)

/-- The existing abort-sequencing setoid on terms at common endpoint bound
`e`. The purity test `pe` selects the pure primitives independently. -/
abbrev setoid : Setoid (Term Φ (Ctx.nil : Ctx Empty τ) β A e) :=
  Intrinsic.abortSetoid pe

/-- The existing abort-sequencing quotient at the same typed interface. -/
abbrev Class : Type :=
  Intrinsic.AbortClass (Φ := Φ) (Γ := (Ctx.nil : Ctx Empty τ)) (β := β) (A := A) (e := e) pe

variable {β A e}

/-- Form the categorical equation class of an intrinsically typed term. -/
abbrev ofTerm (a : Term Φ (Ctx.nil : Ctx Empty τ) β A e) : Class (Φ := Φ) pe β A e :=
  Intrinsic.abortClass pe a

/-- Equality in the coherent shared-tensor, central-unit, locally small
strong Elgot Freyd models that respect primitive purity. Quantifying over
typing derivations gives a validity predicate on the typed endpoints. -/
def Valid (a b : Term Φ (Ctx.nil : Ctx Empty τ) β A e) : Prop :=
  ∀ (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a.val A)
    (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b.val A),
    RepairedLocallySmallValidity pe da db

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations
