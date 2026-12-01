module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms

open CategoryTheory
open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
  (NamedContext.closeDerivation NamedContext.denote_eq_iff_closed
    NamedContext.typingCoherent_named_of_closing)

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Proofs

universe w

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν] (pe : ε) {Γ : Ctx ν τ}
  {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
  {a b : Term Φ Γ β A e}

/-- Closing preserves validity: a model admitted for the closed judgment is
coherent for every name type, and closing changes denotations only by an
isomorphism of environments. -/
public theorem valid_closeTerm (h : Valid pe a b) :
    CategoricalEquations.Valid pe (closeTerm a) (closeTerm b) := by
  obtain ⟨da⟩ := Derivation.ofHasType a.prop.1
  obtain ⟨db⟩ := Derivation.ofHasType b.prop.1
  refine (CategoricalEquations.valid_iff_repairedLocallySmallValidity pe
    (NamedContext.closeDerivation da) (NamedContext.closeDerivation db)).mpr ?_
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact (NamedContext.denote_eq_iff_closed J M da db).mp
    (h da db J M (NamedContext.typingCoherent_named_of_closing J M coherent) shared pureInstr)

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Proofs
